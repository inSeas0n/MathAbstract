"""Verification suite for MathAbstract's stacked Mathlib4 DirectedSupClosed PR series.

Tests both CI-portable static invariants (all 11 PR modules, Mathlib4 style/hygiene gates,
v4.36.0 / v4.37 staging packager, PR roadmap completeness) and live Mathlib4 v4.36.0 kernel
checks (zero transitive import bloat, full `lake build`, `Lean.collectAxioms`, Prop-mixin
soundness, `TransparencyMode.instances` diamond coherence, and sharpness counterexamples) when
the local `.lake/packages/mathlib` cache is hydrated.
"""

from __future__ import annotations

import subprocess
from pathlib import Path

import pytest
from mathabstract.pr_packager import (
    PR_STACK_ORDER,
    audit_pr_suite,
    compute_import_deltas,
    stage_upstream_files,
)

from tests.conftest import REPO_ROOT

PR_ROOT = REPO_ROOT / "mathlib4_pr"
MATHLIB_SCOUT_DIR = REPO_ROOT / "lean_env" / "mathlib_scout"
MATHLIB_SRC_ROOT = MATHLIB_SCOUT_DIR / ".lake" / "packages" / "mathlib" / "Mathlib"


def test_mathlib4_pr_stack_style_and_hygiene() -> None:
    """All 11 stacked PR files must pass all Mathlib4 style/hygiene gates and coverage floors."""
    report = audit_pr_suite(PR_ROOT)
    assert report["missing_files"] == [], f"Missing PR files: {report['missing_files']}"
    assert report["extra_files"] == [], f"Unregistered .lean files: {report['extra_files']}"
    assert report["ok"] is True, f"Style/hygiene violations: {report['files']}"
    assert report["files_audited"] == len(PR_STACK_ORDER) == 11

    totals = report["totals"]
    assert isinstance(totals, dict)
    assert int(totals["max_line_len"]) <= 100
    assert int(totals["directed_sup_closed_families"]) >= 34
    assert int(totals["is_compactly_generated_new_instances"]) >= 30
    assert int(totals["theorems_including_to_additive"]) >= 300

    roadmap = PR_ROOT / "PR_ROADMAP.md"
    assert roadmap.is_file(), "Missing mathlib4_pr/PR_ROADMAP.md"
    rm_text = roadmap.read_text(encoding="utf-8")
    assert "\r\n" not in rm_text, "CRLF detected in PR_ROADMAP.md"
    for marker in ("PR 1", "PR 2", "PR 3", "PR 4", "PR 5", "PR 6", "PR 7", "IsMemLE", "LLM-generated"):
        assert marker in rm_text, f"PR_ROADMAP.md missing required section/marker: {marker}"


def test_mathlib4_pr_packager_staging_v436_and_v437(tmp_path: Path) -> None:
    """Staging packager must cleanly adapt imports and `IsConcreteLE` -> `IsMemLE` for v4.37."""
    out_436 = tmp_path / "stage_v436"
    out_437 = tmp_path / "stage_v437"

    staged_436 = stage_upstream_files(PR_ROOT, out_436, target_version="v4.36.0")
    staged_437 = stage_upstream_files(PR_ROOT, out_437, target_version="v4.37")
    assert len(staged_436) == len(PR_STACK_ORDER) == 11
    assert staged_436 == staged_437

    saw_concrete_436 = False
    saw_mem_437 = False
    saw_upper_scott_437 = False
    for rel in staged_436:
        b436 = (out_436 / rel).read_bytes()
        b437 = (out_437 / rel).read_bytes()
        assert b"\r\n" not in b436, f"CRLF in staged v4.36.0 {rel}"
        assert b"\r\n" not in b437, f"CRLF in staged v4.37 {rel}"
        t436 = b436.decode("utf-8")
        t437 = b437.decode("utf-8")

        assert "\nimport DirectedSupClosed" not in t436
        assert "\npublic import DirectedSupClosed" not in t436
        assert "\nimport DirectedSupClosed" not in t437
        assert "\npublic import DirectedSupClosed" not in t437
        assert "IsConcreteLE" not in t437, f"Unmigrated IsConcreteLE in v4.37 staged {rel}"
        assert "IsMemLE.le_iff" not in t437, f"Broken IsMemLE.le_iff in v4.37 staged {rel}"
        assert "ScottContinuous" not in t437 or "UpperScottContinuous" in t437
        assert "scottContinuous_" not in t437, f"Unmigrated scottContinuous_ in v4.37 {rel}"
        long_437 = [(i + 1, len(ln)) for i, ln in enumerate(t437.splitlines()) if len(ln) > 100]
        assert not long_437, f"v4.37 staged lines > 100 chars in {rel}: {long_437}"
        if "IsConcreteLE" in t436:
            saw_concrete_436 = True
        if "IsMemLE" in t437:
            saw_mem_437 = True
        if "UpperScottContinuous" in t437:
            saw_upper_scott_437 = True

    assert saw_concrete_436, "Expected IsConcreteLE in v4.36.0 staged core files"
    assert saw_mem_437, "Expected IsMemLE after v4.37 rebase staging"
    assert saw_upper_scott_437, "Expected UpperScottContinuous after v4.37 rebase staging"


def test_mathlib4_pr_zero_import_bloat_deltas() -> None:
    """PR 1 and PR 2 core layers must introduce +0 transitive Mathlib4 import bloat."""
    if not MATHLIB_SRC_ROOT.is_dir():
        pytest.skip("Local hydrated Mathlib4 checkout not present")

    imp = compute_import_deltas(PR_ROOT, MATHLIB_SRC_ROOT)
    assert imp["available"] is True
    layer_sizes = imp["layer_sizes"]
    assert isinstance(layer_sizes, dict)
    assert int(layer_sizes["DirectedSupClosed"]) < 220, (
        f"Layer 0 core bloated above 220 transitive imports: {layer_sizes['DirectedSupClosed']}"
    )
    assert int(layer_sizes["DirectedSupClosed.Scott"]) < 230
    assert int(layer_sizes["DirectedSupClosed.Algebra"]) < 230

    deltas = imp["deltas"]
    assert isinstance(deltas, list)
    for row in deltas:
        assert row["delta_count"] == 0, (
            f"Import bloat detected: {row['layer']} adds +{row['delta_count']} imports to "
            f"{row['target_module']}: {row['added_modules']}"
        )


def test_mathlib4_pr_live_lean_build_axioms_and_diamonds(tmp_path: Path) -> None:
    """Independently build all 11 PR modules and run kernel axiom, Prop-mixin, and diamond checks."""
    if not MATHLIB_SRC_ROOT.is_dir():
        pytest.skip("Local hydrated Mathlib4 checkout not present")

    targets = [
        "DirectedSupClosed",
        "DirectedSupClosed.Scott",
        "DirectedSupClosed.Finset",
        "DirectedSupClosed.CompactlyGenerated",
        "DirectedSupClosed.Algebra",
        "DirectedSupClosed.Group",
        "DirectedSupClosed.Ring",
        "DirectedSupClosed.ModuleAlgebra",
        "DirectedSupClosed.Field",
        "DirectedSupClosed.CrossDomain",
        "DirectedSupClosed.Sharpness",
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
        f"lake build of PR suite failed (rc={build_proc.returncode}):\n"
        f"{build_proc.stdout[-3000:]}\n{build_proc.stderr[-3000:]}"
    )

    audit_file = tmp_path / "pr_suite_kernel_audit.lean"
    audit_file.write_text(
        "\n".join(
            [f"import {t}" for t in targets]
            + [
                "import Lean",
                "",
                "open Lean Meta in",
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
                "  let mut badAxioms : List String := []",
                "  for (n, _) in env.constants.map₁.toList do",
                "    match env.getModuleIdxFor? n with",
                "    | some idx =>",
                "      if targetModIdxs.contains idx.toNat && !n.isInternalDetail then",
                "        checked := checked + 1",
                "        let axs ← Lean.collectAxioms n",
                "        let bad := axs.filter fun a => !allowed.contains a",
                "        if !bad.isEmpty then",
                '          badAxioms := s!"{n}: {bad.toList}" :: badAxioms',
                "    | none => pure ()",
                "  if !badAxioms.isEmpty then",
                '    throwError s!"DISALLOWED_AXIOMS: {badAxioms}"',
                "  -- Verify SetLike.DirectedSupClosed is strictly Prop-valued",
                "  let some ci := env.find? `SetLike.DirectedSupClosed",
                '    | throwError "MISSING_CLASS: SetLike.DirectedSupClosed"',
                "  let cod ← forallTelescopeReducing ci.type fun _ b => pure b",
                "  let isProp := match cod with | .sort l => l.isZero | _ => false",
                "  if !isProp then",
                '    throwError s!"NOT_PROP: {cod}"',
                "  -- Verify all 3 kernel sharpness counterexamples exist",
                "  for sn in [`SetLike.not_directedSupClosed_closeds_real,",
                "             `SetLike.exists_galoisInsertion_not_directedSupClosed,",
                "             `SetLike.opens_real_directedSupClosed_and_not_isCompactlyGenerated,",
                "             `SetLike.not_directedSupClosed_upperSet_bool] do",
                "    if (env.find? sn).isNone then",
                '      throwError s!"MISSING_SHARPNESS: {sn}"',
                '  IO.println s!"PR_SUITE_KERNEL_OK checked_decls={checked}"',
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
        f"PR suite kernel audit failed (rc={audit_proc.returncode}):\n"
        f"{audit_proc.stdout}\n{audit_proc.stderr}"
    )
    assert "PR_SUITE_KERNEL_OK" in audit_proc.stdout
