"""Verification suite for MathAbstract's Track-1 FCA next-cluster modules (`mathlib4_pr_next/`).

Validates both CI-portable static style/hygiene invariants on all 3 `SetLikeNext` modules
(`InfClosed.lean`, `MapComap.lean`, `BirkhoffFrink.lean`) and live hydrated Mathlib4 v4.36.0
checks (+0 transitive import bloat on Layer 0, full `lake build`, `-D warningAsError=true
-D autoImplicit=false`, `Lean.collectAxioms`, `Prop`-mixin soundness, Batteries `#lint` = 0,
and complete 2x2 sharpness separation).
"""

from __future__ import annotations

import subprocess
from collections import deque
from pathlib import Path

import pytest
from mathabstract.pr_packager import _parse_imports, audit_lean_file

from tests.conftest import REPO_ROOT

PR_NEXT_ROOT = REPO_ROOT / "mathlib4_pr_next"
SETLIKE_NEXT_DIR = PR_NEXT_ROOT / "SetLikeNext"
MATHLIB_SCOUT_DIR = REPO_ROOT / "lean_env" / "mathlib_scout"
MATHLIB_SRC_ROOT = MATHLIB_SCOUT_DIR / ".lake" / "packages" / "mathlib" / "Mathlib"

SETLIKE_NEXT_FILES = [
    "SetLikeNext/InfClosed.lean",
    "SetLikeNext/MapComap.lean",
    "SetLikeNext/BirkhoffFrink.lean",
]


def _transitive_mathlib_imports(seed_mods: list[str], mathlib_root: Path) -> set[str]:
    """Compute transitive closure of `Mathlib.*` imports from `seed_mods`."""
    cache: dict[str, set[str]] = {}
    seen: set[str] = set()
    q: deque[str] = deque(m for m in seed_mods if m.startswith("Mathlib."))
    while q:
        mod = q.popleft()
        if mod in seen:
            continue
        seen.add(mod)
        if mod not in cache:
            parts = mod.split(".")
            fpath = mathlib_root.joinpath(*parts[1:]).with_suffix(".lean")
            if fpath.is_file():
                cache[mod] = {m for m in _parse_imports(fpath) if m.startswith("Mathlib.")}
            else:
                cache[mod] = set()
        for nxt in cache[mod]:
            if nxt not in seen:
                q.append(nxt)
    return seen


def test_setlikenext_style_hygiene_and_report() -> None:
    """All 3 SetLikeNext Lean modules and their FCA report must satisfy Mathlib4 hygiene gates."""
    actual = sorted(p.relative_to(PR_NEXT_ROOT).as_posix() for p in PR_NEXT_ROOT.rglob("*.lean"))
    assert actual == sorted(SETLIKE_NEXT_FILES), f"Unexpected SetLikeNext file set: {actual}"

    total_theorems = 0
    for rel in SETLIKE_NEXT_FILES:
        fpath = PR_NEXT_ROOT / rel
        res = audit_lean_file("NEXT", fpath, PR_NEXT_ROOT, rel)
        assert res.violations == [], f"Style/hygiene violations in {rel}: {res.violations}"
        assert res.max_line_len <= 100
        total_theorems += res.theorems_declared + res.to_additive_multiplier_theorems

    assert total_theorems >= 60, f"Expected >= 60 theorems in SetLikeNext, got {total_theorems}"

    report = REPO_ROOT / "reports" / "track1_fca_next_clusters.md"
    assert report.is_file(), "Missing reports/track1_fca_next_clusters.md"
    raw_report = report.read_bytes()
    assert b"\r\n" not in raw_report, "CRLF detected in reports/track1_fca_next_clusters.md"
    report_txt = raw_report.decode("utf-8")
    for marker in ("InfClosed", "MapComap", "Birkhoff", "Closeds", "Opens", "UpperSet"):
        assert marker in report_txt, f"Missing expected marker `{marker}` in FCA report"


def test_setlikenext_zero_import_bloat_deltas() -> None:
    """Layer-0 `SetLikeNext.InfClosed` and `SetLikeNext.MapComap` must add +0 transitive imports."""
    if not MATHLIB_SRC_ROOT.is_dir():
        pytest.skip("Local hydrated Mathlib4 checkout not present")

    targets = [
        "Mathlib.Algebra.Group.Subsemigroup.Membership",
        "Mathlib.Algebra.Group.Submonoid.Membership",
        "Mathlib.Algebra.Group.Subgroup.Basic",
        "Mathlib.Algebra.Ring.Subsemiring.Basic",
        "Mathlib.Algebra.Ring.Subring.Basic",
        "Mathlib.Algebra.Module.Submodule.Basic",
        "Mathlib.Algebra.Algebra.Subalgebra.Basic",
        "Mathlib.Algebra.Field.Subfield.Basic",
        "Mathlib.Order.Sublattice",
        "Mathlib.Order.Ideal",
        "Mathlib.Topology.Sets.Closeds",
    ]
    for mod_name in ("InfClosed", "MapComap"):
        direct = _parse_imports(SETLIKE_NEXT_DIR / f"{mod_name}.lean")
        trans = _transitive_mathlib_imports(direct, MATHLIB_SRC_ROOT)
        assert len(trans) < 205, f"SetLikeNext.{mod_name} bloated: {len(trans)} transitive imports"
        for target in targets:
            t_trans = _transitive_mathlib_imports([target], MATHLIB_SRC_ROOT)
            added = sorted(trans - t_trans)
            assert added == [], f"SetLikeNext.{mod_name} adds +{len(added)} to {target}: {added}"


def test_setlikenext_live_lean_build_axioms_and_lint(tmp_path: Path) -> None:
    """Build all 3 SetLikeNext modules and run kernel axiom, Prop-mixin, and Batteries #lint."""
    if not MATHLIB_SRC_ROOT.is_dir():
        pytest.skip("Local hydrated Mathlib4 checkout not present")

    targets = [
        "SetLikeNext.InfClosed",
        "SetLikeNext.MapComap",
        "SetLikeNext.BirkhoffFrink",
    ]
    build_proc = subprocess.run(
        ["lake", "--dir", str(MATHLIB_SCOUT_DIR), "build", *targets],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=300.0,
        check=False,
    )
    assert build_proc.returncode == 0, (
        f"lake build of SetLikeNext failed (rc={build_proc.returncode}):\n"
        f"{build_proc.stdout[-3000:]}\n{build_proc.stderr[-3000:]}"
    )

    audit_file = tmp_path / "setlikenext_kernel_audit.lean"
    audit_file.write_text(
        "\n".join(
            [f"import {t}" for t in targets]
            + [
                "import Batteries.Tactic.Lint",
                "import Lean",
                "",
                "open Lean Meta Batteries.Tactic.Lint in",
                "#eval show MetaM Unit from do",
                "  let env ← getEnv",
                "  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
                "  let targetMods : List Name := ["
                + ", ".join(f"`{t}" for t in targets)
                + "]",
                "  let mut targetModIdxs : List Nat := []",
                "  for m in targetMods do",
                "    match env.getModuleIdx? m with",
                "    | some idx => targetModIdxs := idx.toNat :: targetModIdxs",
                '    | none => throwError s!"MODULE_NOT_IMPORTED: {m}"',
                "  let mut checked := 0",
                "  let mut declsArr : Array Name := #[]",
                "  let mut badAxioms : List String := []",
                "  for (n, _) in env.constants.map₁.toList do",
                "    match env.getModuleIdxFor? n with",
                "    | some idx =>",
                "      if targetModIdxs.contains idx.toNat && !n.isInternalDetail then",
                "        checked := checked + 1",
                "        declsArr := declsArr.push n",
                "        let axs ← Lean.collectAxioms n",
                "        let bad := axs.filter fun a => !allowed.contains a",
                "        if !bad.isEmpty then",
                '          badAxioms := s!"{n}: {bad.toList}" :: badAxioms',
                "    | none => pure ()",
                "  if !badAxioms.isEmpty then",
                '    throwError s!"DISALLOWED_AXIOMS: {badAxioms}"',
                "  let some ci := env.find? `SetLike.InfClosed",
                '    | throwError "MISSING_CLASS: SetLike.InfClosed"',
                "  let cod ← forallTelescopeReducing ci.type fun _ b => pure b",
                "  let isProp := match cod with | .sort l => l.isZero | _ => false",
                "  if !isProp then",
                '    throwError s!"NOT_PROP: {cod}"',
                "  for req in [`SetLike.mooreClosure, `SetLike.mooreGI,",
                "              `SetLike.infClosed_iff_exists_galoisInsertion,",
                "              `SetLike.gc_map_comap_of_coe,",
                "              `SetLike.isCompactlyGenerated_of_infClosed_directedSupClosed,",
                "              `SetLike.wellFoundedGT_iff_forall_exists_finset,",
                "              `SetLike.closeds_real_infClosed_and_not_directedSupClosed,",
                "              `SetLike.opens_real_not_infClosed_and_directedSupClosed,",
                "              `SetLike.upperSet_bool_not_infClosed_and_not_directedSupClosed] do",
                "    if (env.find? req).isNone then",
                '      throwError s!"MISSING_DECL: {req}"',
                "  let checks ← getChecks true none none",
                "  let results ← lintCore declsArr checks",
                "  let mut lintIssues : List String := []",
                "  for (linter, errs) in results do",
                "    for (declName, msg) in errs.toList do",
                "      let txt ← msg.toString",
                '      lintIssues := s!"[{linter.name}] {declName}: {txt}" :: lintIssues',
                "  if !lintIssues.isEmpty then",
                '    throwError s!"BATTERIES_LINT_FAILED: {lintIssues}"',
                '  IO.println s!"SETLIKENEXT_KERNEL_OK checked_decls={checked}"',
            ]
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )

    audit_proc = subprocess.run(
        ["lake", "--dir", str(MATHLIB_SCOUT_DIR), "env", "lean", str(audit_file)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=180.0,
        check=False,
    )
    assert audit_proc.returncode == 0, (
        f"SetLikeNext kernel/lint audit failed (rc={audit_proc.returncode}):\n"
        f"{audit_proc.stdout}\n{audit_proc.stderr}"
    )
    assert "SETLIKENEXT_KERNEL_OK" in audit_proc.stdout
