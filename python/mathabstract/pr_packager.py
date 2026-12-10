"""Upstream Mathlib4 PR Packager, Style Auditor, and Import-Graph Delta Verifier.

Audits the stacked `mathlib4_pr/` PR series (`DirectedSupClosed` + 10 submodules) against all
Mathlib4 v4.36.0 / v4.37 upstream gates, computes exact transitive import-graph deltas against a
local Mathlib4 checkout when present, and stages version-adapted upstream files (`IsConcreteLE` on
v4.36.0 or `IsMemLE` on v4.37+ following upstream PR #44353).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import deque
from dataclasses import asdict, dataclass, field
from pathlib import Path

PR_STACK_ORDER: tuple[tuple[str, str, str], ...] = (
    (
        "PR1a",
        "DirectedSupClosed.lean",
        "Mathlib/Order/CompleteLattice/DirectedSupClosed.lean",
    ),
    (
        "PR1b",
        "DirectedSupClosed/Scott.lean",
        "Mathlib/Order/CompleteLattice/DirectedSupClosed/Scott.lean",
    ),
    (
        "PR2a",
        "DirectedSupClosed/Finset.lean",
        "Mathlib/Order/CompleteLattice/DirectedSupClosed/Finset.lean",
    ),
    (
        "PR2b",
        "DirectedSupClosed/CompactlyGenerated.lean",
        "Mathlib/Order/CompleteLattice/DirectedSupClosed/CompactlyGenerated.lean",
    ),
    (
        "PR2c",
        "DirectedSupClosed/Algebra.lean",
        "Mathlib/Algebra/Group/Subsemigroup/DirectedSupClosed.lean",
    ),
    (
        "PR3",
        "DirectedSupClosed/Group.lean",
        "Mathlib/Algebra/Group/DirectedSupClosed.lean",
    ),
    (
        "PR4",
        "DirectedSupClosed/Ring.lean",
        "Mathlib/Algebra/Ring/DirectedSupClosed.lean",
    ),
    (
        "PR5",
        "DirectedSupClosed/ModuleAlgebra.lean",
        "Mathlib/Algebra/Module/DirectedSupClosed.lean",
    ),
    (
        "PR6",
        "DirectedSupClosed/Field.lean",
        "Mathlib/FieldTheory/DirectedSupClosed.lean",
    ),
    (
        "PR7a",
        "DirectedSupClosed/CrossDomain.lean",
        "Mathlib/Order/CompleteLattice/DirectedSupClosed/CrossDomain.lean",
    ),
    (
        "PR7b",
        "DirectedSupClosed/Sharpness.lean",
        "Mathlib/Order/CompleteLattice/DirectedSupClosed/Sharpness.lean",
    ),
)

FORBIDDEN_LEAN_TOKENS: tuple[tuple[str, str], ...] = (
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", "axiom declaration"),
    (r"(?m)^\s*(?:private\s+|protected\s+)?unsafe\b", "unsafe declaration"),
    (r"@\[[^\]]*\bcsimp\b", "@[csimp]"),
    (r"@\[[^\]]*\bextern\b", "@[extern]"),
    (r"@\[[^\]]*\bimplemented_by\b", "@[implemented_by]"),
    (r"(?m)^\s*import\s+all\b", "import all"),
)

# Upstream Mathlib4 module import rewrites when staging from standalone `DirectedSupClosed` lib
LOCAL_TO_UPSTREAM_IMPORTS: dict[str, str] = {
    "DirectedSupClosed": "Mathlib.Order.CompleteLattice.DirectedSupClosed",
    "DirectedSupClosed.Scott": "Mathlib.Order.CompleteLattice.DirectedSupClosed.Scott",
    "DirectedSupClosed.Finset": "Mathlib.Order.CompleteLattice.DirectedSupClosed.Finset",
    "DirectedSupClosed.CompactlyGenerated": (
        "Mathlib.Order.CompleteLattice.DirectedSupClosed.CompactlyGenerated"
    ),
    "DirectedSupClosed.Algebra": "Mathlib.Algebra.Group.Subsemigroup.DirectedSupClosed",
    "DirectedSupClosed.Group": "Mathlib.Algebra.Group.DirectedSupClosed",
    "DirectedSupClosed.Ring": "Mathlib.Algebra.Ring.DirectedSupClosed",
    "DirectedSupClosed.ModuleAlgebra": "Mathlib.Algebra.Module.DirectedSupClosed",
    "DirectedSupClosed.Field": "Mathlib.FieldTheory.DirectedSupClosed",
    "DirectedSupClosed.CrossDomain": (
        "Mathlib.Order.CompleteLattice.DirectedSupClosed.CrossDomain"
    ),
    "DirectedSupClosed.Sharpness": "Mathlib.Order.CompleteLattice.DirectedSupClosed.Sharpness",
}


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip nested Lean block comments `/- ... -/`, line comments `-- ...`, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_string = False
                out.append('""')
                i += 1
            else:
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block_depth = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_string = True
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


@dataclass
class FileAuditResult:
    """Audit result for a single PR Lean source file."""

    pr_id: str
    rel_path: str
    upstream_target: str
    line_count: int
    max_line_len: int
    directed_sup_instances: int
    compactly_generated_instances: int
    theorems_declared: int
    to_additive_multiplier_instances: int
    to_additive_multiplier_compact: int
    to_additive_multiplier_theorems: int
    violations: list[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return not self.violations


def _count_decls(clean_src: str) -> tuple[int, int, int, int, int, int]:
    """Count DirectedSupClosed instances, IsCompactlyGenerated instances, and theorems (+ twins)."""
    lines = clean_src.splitlines()
    dsc = 0
    dsc_add = 0
    cg = 0
    cg_add = 0
    thms = 0
    thms_add = 0

    pending_to_add = False
    for line in lines:
        s = line.strip()
        if not s:
            continue
        if "@[to_additive" in s:
            pending_to_add = True
        if re.match(r"^(?:protected\s+|private\s+)?instance\b", s):
            if "DirectedSupClosed" in s:
                dsc += 1
                if pending_to_add:
                    dsc_add += 1
            if "IsCompactlyGenerated" in s:
                cg += 1
                if pending_to_add:
                    cg_add += 1
            pending_to_add = False
        elif re.match(r"^(?:protected\s+|private\s+)?(?:theorem|lemma)\s+", s):
            thms += 1
            if pending_to_add:
                thms_add += 1
            pending_to_add = False
        elif re.match(r"^(?:protected\s+|private\s+)?(?:def|abbrev|class|structure)\s+", s):
            pending_to_add = False
        elif not s.startswith("@["):
            # Keep pending_to_add across multi-line attribute headers, reset on code body
            if any(
                s.startswith(tok)
                for tok in ("namespace ", "end ", "section ", "variable ", "open ", "import ")
            ):
                pending_to_add = False
    return dsc, dsc_add, cg, cg_add, thms, thms_add


def audit_lean_file(pr_id: str, path: Path, pr_root: Path, upstream_target: str) -> FileAuditResult:
    """Audit a single Lean file against all Mathlib4 v4.36.0 / v4.37 upstream gates."""
    rel_path = path.relative_to(pr_root).as_posix()
    raw_bytes = path.read_bytes()
    violations: list[str] = []
    if b"\r\n" in raw_bytes:
        violations.append("CRLF line endings detected (LF required)")
    raw = raw_bytes.decode("utf-8")
    lines = raw.splitlines()
    if len(lines) < 6:
        violations.append("File shorter than minimum Mathlib4 header")
    else:
        if lines[0] != "/-":
            violations.append("Missing opening `/-` copyright banner on line 1")
        if "Copyright (c) 2026 Jordan D. Endres. All rights reserved." not in lines[1]:
            violations.append("Missing Apache-2.0 Jordan D. Endres copyright line")
        if "Released under Apache 2.0 license as described in the file LICENSE." not in lines[2]:
            violations.append("Missing Apache-2.0 license header line")
        if "Authors: Jordan D. Endres" not in lines[3]:
            violations.append("Missing Authors: Jordan D. Endres header line")

    if "module" not in lines[:10]:
        violations.append("Missing Lean 4 module system header (`module`) in first 10 lines")
    if "@[expose] public section" not in raw:
        violations.append("Missing `@[expose] public section`")

    long_lines = [(i + 1, len(ln)) for i, ln in enumerate(lines) if len(ln) > 100]
    if long_lines:
        violations.append(f"Lines exceeding 100 chars: {long_lines[:5]}")

    bad_hash = [
        i + 1
        for i, ln in enumerate(lines)
        if ln.lstrip().startswith(("#eval", "#print", "#check"))
    ]
    if bad_hash:
        violations.append(f"Forbidden hash commands on lines: {bad_hash}")

    clean = strip_lean_comments_and_strings(raw)
    if "outParam" in clean:
        violations.append("Forbidden `outParam` detected outside comments")
    if " => " in clean:
        violations.append("ASCII ` => ` arrow found; use Unicode `↦` in lambdas")
    for pat, label in FORBIDDEN_LEAN_TOKENS:
        if re.search(pat, clean) is not None:
            violations.append(f"Forbidden Lean token `{label}` detected")

    dsc, dsc_add, cg, cg_add, thms, thms_add = _count_decls(clean)
    return FileAuditResult(
        pr_id=pr_id,
        rel_path=rel_path,
        upstream_target=upstream_target,
        line_count=len(lines),
        max_line_len=max((len(ln) for ln in lines), default=0),
        directed_sup_instances=dsc,
        compactly_generated_instances=cg,
        theorems_declared=thms,
        to_additive_multiplier_instances=dsc_add,
        to_additive_multiplier_compact=cg_add,
        to_additive_multiplier_theorems=thms_add,
        violations=violations,
    )


def audit_pr_suite(pr_root: Path) -> dict[str, object]:
    """Run full static Mathlib4 gate audit & inventory across all files in `mathlib4_pr/`."""
    results: list[FileAuditResult] = []
    missing_files: list[str] = []

    for pr_id, rel_path, upstream_target in PR_STACK_ORDER:
        fpath = pr_root / rel_path
        if not fpath.is_file():
            missing_files.append(rel_path)
            continue
        results.append(audit_lean_file(pr_id, fpath, pr_root, upstream_target))

    # Also catch any extra untracked .lean files in pr_root
    expected_set = {rel for _, rel, _ in PR_STACK_ORDER}
    extra_files = sorted(
        p.relative_to(pr_root).as_posix()
        for p in pr_root.rglob("*.lean")
        if p.relative_to(pr_root).as_posix() not in expected_set
    )

    total_dsc = sum(r.directed_sup_instances + r.to_additive_multiplier_instances for r in results)
    total_cg = sum(
        r.compactly_generated_instances + r.to_additive_multiplier_compact for r in results
    )
    total_thms = sum(r.theorems_declared + r.to_additive_multiplier_theorems for r in results)
    all_ok = (not missing_files) and all(r.ok for r in results)

    return {
        "ok": all_ok,
        "files_audited": len(results),
        "missing_files": missing_files,
        "extra_files": extra_files,
        "totals": {
            "lines": sum(r.line_count for r in results),
            "max_line_len": max((r.max_line_len for r in results), default=0),
            "directed_sup_closed_families": total_dsc,
            "is_compactly_generated_new_instances": total_cg,
            "theorems_including_to_additive": total_thms,
            "explicit_theorems": sum(r.theorems_declared for r in results),
        },
        "files": [asdict(r) for r in results],
    }


def _parse_imports(path: Path) -> list[str]:
    """Extract all `import` and `public import` module names from a Lean file."""
    mods: list[str] = []
    for line in path.read_text(encoding="utf-8", errors="ignore").splitlines():
        m = re.match(r"^\s*(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)", line)
        if m:
            mods.append(m.group(1))
    return mods


def compute_import_deltas(pr_root: Path, mathlib_root: Path) -> dict[str, object]:
    """Compute exact transitive Mathlib4 import-graph deltas for PR 1 and PR 2 core modules."""
    if not mathlib_root.is_dir():
        return {"available": False, "reason": f"Mathlib root not found: {mathlib_root}"}

    cache: dict[str, list[str]] = {}

    def get_direct_imports(mod: str) -> list[str]:
        if mod in cache:
            return cache[mod]
        if mod.startswith("Mathlib."):
            rel = mod.removeprefix("Mathlib.").replace(".", "/") + ".lean"
            p = mathlib_root / rel
            imps = _parse_imports(p) if p.is_file() else []
        elif mod == "DirectedSupClosed" or mod.startswith("DirectedSupClosed."):
            rel = mod.replace(".", "/") + ".lean"
            p = pr_root / rel
            imps = _parse_imports(p) if p.is_file() else []
        else:
            imps = []
        cache[mod] = imps
        return imps

    def closure(start_mods: list[str]) -> set[str]:
        seen: set[str] = set()
        q: deque[str] = deque(start_mods)
        while q:
            m = q.popleft()
            if m in seen:
                continue
            seen.add(m)
            for nxt in get_direct_imports(m):
                if nxt.startswith("Mathlib.") or nxt.startswith("DirectedSupClosed"):
                    if nxt not in seen:
                        q.append(nxt)
        return {m for m in seen if m.startswith("Mathlib.")}

    core_layers = {
        "DirectedSupClosed": closure(["DirectedSupClosed"]),
        "DirectedSupClosed.Scott": closure(["DirectedSupClosed.Scott"]),
        "DirectedSupClosed.Finset": closure(["DirectedSupClosed.Finset"]),
        "DirectedSupClosed.CompactlyGenerated": closure(["DirectedSupClosed.CompactlyGenerated"]),
        "DirectedSupClosed.Algebra": closure(["DirectedSupClosed.Algebra"]),
    }

    target_checks = [
        ("Mathlib.Algebra.Group.Subsemigroup.Membership", "DirectedSupClosed"),
        ("Mathlib.Algebra.Group.Subsemigroup.Membership", "DirectedSupClosed.Algebra"),
        ("Mathlib.Algebra.Group.Submonoid.Membership", "DirectedSupClosed"),
        ("Mathlib.Algebra.Group.Submonoid.Membership", "DirectedSupClosed.Finset"),
        ("Mathlib.Algebra.Group.Submonoid.Membership", "DirectedSupClosed.CompactlyGenerated"),
        ("Mathlib.Algebra.Group.Subgroup.Lattice", "DirectedSupClosed.Finset"),
        ("Mathlib.Algebra.Ring.Subsemiring.Basic", "DirectedSupClosed.CompactlyGenerated"),
        ("Mathlib.Algebra.Ring.Subring.Basic", "DirectedSupClosed.CompactlyGenerated"),
        ("Mathlib.LinearAlgebra.Span.Basic", "DirectedSupClosed.CompactlyGenerated"),
        ("Mathlib.Algebra.Algebra.Subalgebra.Directed", "DirectedSupClosed.CompactlyGenerated"),
        ("Mathlib.Algebra.Field.Subfield.Basic", "DirectedSupClosed.CompactlyGenerated"),
        ("Mathlib.FieldTheory.IntermediateField.Adjoin.Basic", "DirectedSupClosed.CompactlyGenerated"),
    ]

    deltas = []
    for target_mod, layer in target_checks:
        base = closure([target_mod])
        added = sorted(core_layers[layer] - base)
        deltas.append(
            {
                "target_module": target_mod,
                "layer": layer,
                "base_mathlib_imports": len(base),
                "layer_mathlib_imports": len(core_layers[layer]),
                "delta_count": len(added),
                "added_modules": added[:10],
            }
        )

    return {
        "available": True,
        "layer_sizes": {k: len(v) for k, v in core_layers.items()},
        "deltas": deltas,
    }


def stage_upstream_files(
    pr_root: Path,
    out_dir: Path,
    target_version: str = "v4.36.0",
) -> list[str]:
    """Emit ready-to-drop Mathlib4 upstream files for `v4.36.0` or `v4.37` (`IsMemLE` rebase)."""
    if target_version not in ("v4.36.0", "v4.37"):
        raise ValueError(f"Unsupported target_version: {target_version!r}")

    written: list[str] = []
    for _, rel_path, upstream_rel in PR_STACK_ORDER:
        src_path = pr_root / rel_path
        if not src_path.is_file():
            continue
        text = src_path.read_text(encoding="utf-8")

        # Rewrite local library imports to Mathlib.* upstream paths
        def _replace_import(m: re.Match[str]) -> str:
            prefix = m.group(1)
            mod = m.group(2)
            return f"{prefix}{LOCAL_TO_UPSTREAM_IMPORTS.get(mod, mod)}"

        text = re.sub(
            r"(?m)^((?:public\s+|meta\s+)?import\s+)(DirectedSupClosed(?:\.[A-Za-z0-9_]+)?)\b",
            _replace_import,
            text,
        )

        # On Mathlib4 v4.37+ (after #42702/#44353 and #45802):
        #   - IsConcreteLE.le_iff -> le_iff_mem_imp_mem, IsConcreteLE -> IsMemLE
        #   - ScottContinuous -> UpperScottContinuous (and scottContinuous -> upperScottContinuous)
        if target_version == "v4.37":
            text = re.sub(r"\bIsConcreteLE\.le_iff\b", "le_iff_mem_imp_mem", text)
            text = re.sub(r"\bIsConcreteLE\b", "IsMemLE", text)
            text = re.sub(r"\bScottContinuous\b", "UpperScottContinuous", text)
            text = re.sub(r"\bscottContinuous\b", "upperScottContinuous", text)
            text = text.replace(
                "directedSupClosed_iff_scottContinuous",
                "directedSupClosed_iff_upperScottContinuous",
            )
            text = text.replace("scottContinuous_coe", "upperScottContinuous_coe")
            text = text.replace("scottContinuous_of_coe_eq", "upperScottContinuous_of_coe_eq")

        dest = out_dir / upstream_rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8", newline="\n")
        written.append(upstream_rel)
    return written


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit and package MathAbstract's stacked Mathlib4 DirectedSupClosed PR series."
    )
    parser.add_argument(
        "--pr-root",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "mathlib4_pr",
        help="Path to mathlib4_pr directory.",
    )
    parser.add_argument(
        "--mathlib-root",
        type=Path,
        default=(
            Path(__file__).resolve().parents[2]
            / "lean_env"
            / "mathlib_scout"
            / ".lake"
            / "packages"
            / "mathlib"
            / "Mathlib"
        ),
        help="Optional local Mathlib4 checkout root for transitive import-graph delta checks.",
    )
    parser.add_argument("--audit", action="store_true", help="Run full Mathlib4 style/hygiene audit.")
    parser.add_argument(
        "--import-deltas", action="store_true", help="Compute transitive Mathlib4 import deltas."
    )
    parser.add_argument("--stage-dir", type=Path, default=None, help="Stage upstream Mathlib files.")
    parser.add_argument(
        "--target",
        choices=("v4.36.0", "v4.37"),
        default="v4.36.0",
        help="Target Mathlib4 version for staged files.",
    )
    parser.add_argument("--json", action="store_true", help="Emit JSON summary to stdout.")
    args = parser.parse_args(argv)

    run_audit = args.audit or (not args.import_deltas and args.stage_dir is None)
    payload: dict[str, object] = {}
    exit_code = 0

    if run_audit:
        audit = audit_pr_suite(args.pr_root)
        payload["audit"] = audit
        if not audit["ok"]:
            exit_code = 1

    if args.import_deltas:
        payload["import_deltas"] = compute_import_deltas(args.pr_root, args.mathlib_root)

    if args.stage_dir is not None:
        staged = stage_upstream_files(args.pr_root, args.stage_dir, target_version=args.target)
        payload["staged"] = {"target": args.target, "count": len(staged), "files": staged}

    if args.json:
        print(json.dumps(payload, indent=2))
    else:
        if "audit" in payload:
            aud = payload["audit"]
            assert isinstance(aud, dict)
            totals = aud["totals"]
            assert isinstance(totals, dict)
            print(
                f"Mathlib4 PR Audit: ok={aud['ok']} files={aud['files_audited']} "
                f"families={totals['directed_sup_closed_families']} "
                f"new_IsCompactlyGenerated={totals['is_compactly_generated_new_instances']} "
                f"theorems={totals['theorems_including_to_additive']} "
                f"max_line_len={totals['max_line_len']}"
            )
            for f in aud["files"]:
                if f["violations"]:
                    print(f"  FAIL {f['rel_path']}: {f['violations']}")
        if "import_deltas" in payload:
            imp = payload["import_deltas"]
            assert isinstance(imp, dict)
            if imp.get("available"):
                print(f"Layer sizes: {imp['layer_sizes']}")
                for d in imp["deltas"]:
                    print(
                        f"  +{d['delta_count']:3d} imports: {d['layer']} -> {d['target_module']}"
                    )
        if "staged" in payload:
            st = payload["staged"]
            assert isinstance(st, dict)
            print(f"Staged {st['count']} files for {st['target']} -> {args.stage_dir}")
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
