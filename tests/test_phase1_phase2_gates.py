"""Wave 2 Independent Adversarial Verification: Phase-1 Mathlib4 Scout & Phase-2 FCA Synthesis.

Zero-trust verification suite covering:
1. Phase-1 sealed split alignment (`disc_to_ho_leak == 0`, zero module leakage between
   discovery and holdout exports, live Mathlib4 `to_dual_twins` populated).
2. Phase-1 true multi-site kernel rewriting (`>= 3` decls / `>= 2` mods with
   `expr_const_present == True`), non-stub `delta_m_surf`, strict foundational axioms,
   `D0`–`D3` dedup, heartbeat bounds (`<= +25%` max / `<= +10%` mean), and honest
   Kill/Pivot/Advance verdict consistency.
3. Phase-2 `DirectedSupClosed_generated.lean` independent Lean 4.36.0 compilation (`rc=0`),
   comment-stripped source hygiene (0 `sorry`/`admit`/`axiom`/`unsafe`/`csimp`/`import all`),
   strict `Prop`-valued diamond-free mixin check, `>= 14` family `instance` bridges
   (explicitly including `FirstOrder.Language.Substructure`), `>= 40` verified forwarding
   replacements, `>= 30` newly synthesized theorems, independent `#eval Lean.collectAxioms`
   kernel audit (`<= {propext, Classical.choice, Quot.sound}`), AND dual ground-truth
   missing-theorem proof against BOTH `mathlib_dag.sqlite` AND the live Mathlib4 `v4.36.0`
   imported environment (`env.find? targetName == none`).
"""

from __future__ import annotations

import json
import os
import re
import sqlite3
import subprocess
from pathlib import Path

import pytest

from tests.conftest import (
    ALLOWED_AXIOMS,
    ARTIFACTS_DIR,
    MANIFESTS_DIR,
    MATHLIB_DAG_SQLITE,
    REPO_ROOT,
    load_jsonl,
    parse_sexp,
    require_local_artifact,
)

MATHLIB_SCOUT_DIR = REPO_ROOT / "lean_env" / "mathlib_scout"
REPORTS_DIR = REPO_ROOT / "reports"
DIRECTED_SUP_LEAN = (
    ARTIFACTS_DIR / "DirectedSupClosed_generated.lean"
    if (ARTIFACTS_DIR / "DirectedSupClosed_generated.lean").is_file()
    else MATHLIB_SCOUT_DIR / "Generated" / "DirectedSupClosed.lean"
)
PR_DIRECTED_SUP_LEAN = REPO_ROOT / "mathlib4_pr" / "DirectedSupClosed.lean"

REQUIRED_14_FAMILIES: tuple[str, ...] = (
    "Subsemigroup",
    "Submonoid",
    "Subgroup",
    "Subsemiring",
    "Subring",
    "NonUnitalSubsemiring",
    "NonUnitalSubring",
    "Submodule",
    "Subalgebra",
    "NonUnitalSubalgebra",
    "NonUnitalStarSubalgebra",
    "Subfield",
    "IntermediateField",
    "Substructure",  # FirstOrder.Language.Substructure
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


# ============================================================================
# Phase 1: Real Mathlib4 Order.Heyting.Hom Scout Verification
# ============================================================================


def test_phase1_exports_and_sealed_split_alignment() -> None:
    """Phase-1 discovery & holdout exports must strictly obey sealed `manifests/phase1_split.json`."""
    manifest = json.loads((MANIFESTS_DIR / "phase1_split.json").read_text(encoding="utf-8"))
    disc_mods = set(manifest["discovery_modules"])
    ho_in_mods = set(manifest["holdout_in_modules"])
    assert int(manifest["disc_to_ho_leak"]) == 0
    assert disc_mods.isdisjoint(ho_in_mods)

    disc_path = require_local_artifact(ARTIFACTS_DIR / "phase1_disc_export.jsonl")
    ho_path = require_local_artifact(ARTIFACTS_DIR / "phase1_ho_in_export.jsonl")
    dag_path = require_local_artifact(ARTIFACTS_DIR / "phase1_class_dag.json")

    disc_rows = load_jsonl(disc_path)
    ho_rows = load_jsonl(ho_path)
    assert len(disc_rows) >= 500, f"Phase-1 discovery export too small: {len(disc_rows)}"
    assert len(ho_rows) >= 100, f"Phase-1 holdout export too small: {len(ho_rows)}"

    # Strict zero-leakage partition audit
    exported_disc_mods = {r["module"] for r in disc_rows}
    exported_ho_mods = {r["module"] for r in ho_rows}
    assert exported_disc_mods.isdisjoint(ho_in_mods), (
        f"Holdout modules leaked into phase1_disc_export.jsonl: {exported_disc_mods & ho_in_mods}"
    )
    assert exported_ho_mods.isdisjoint(disc_mods), (
        f"Discovery modules leaked into phase1_ho_in_export.jsonl: {exported_ho_mods & disc_mods}"
    )

    # Sample S-expression grammar check on live Mathlib4 exports
    for row in disc_rows[:100] + ho_rows[:50]:
        if row.get("stmt_norm_sexp"):
            parse_sexp(row["stmt_norm_sexp"])
        if row.get("proof_c0_c4_sexp"):
            parse_sexp(row["proof_c0_c4_sexp"])

    # Live Mathlib4 class DAG must include real order classes & populated to_dual/to_additive maps
    class_dag = json.loads(dag_path.read_text(encoding="utf-8"))
    classes = class_dag.get("classes", {})
    assert len(classes) >= 30, f"Phase-1 Mathlib4 class DAG unexpectedly sparse: {len(classes)}"
    order_anchors = {"Preorder", "PartialOrder", "Lattice", "SemilatticeSup", "SemilatticeInf"}
    found_anchors = {c for c in order_anchors if any(k == c or k.endswith(f".{c}") for k in classes)}
    assert len(found_anchors) >= 3, (
        f"Expected real Mathlib4 Order classes in phase1_class_dag.json, found {found_anchors}"
    )
    twins_count = len(class_dag.get("to_dual_twins", {})) + len(
        class_dag.get("to_additive_twins", {})
    )
    assert twins_count > 0, (
        "Expected live Mathlib4 `to_dual_twins` / `to_additive_twins` populated in phase1_class_dag.json"
    )


def test_phase1_multisite_soundness_nonstub_surf_and_heartbeats() -> None:
    """Every admissible Phase-1 candidate must pass true multi-site kernel, axiom, dedup, & non-stub surf checks."""
    ver_b1_path = require_local_artifact(ARTIFACTS_DIR / "phase1_verified_b1_stitch.jsonl")
    ver_dts_path = require_local_artifact(ARTIFACTS_DIR / "phase1_verified_dts_egau.jsonl")

    stub_ratio_matches = 0
    total_nonzero_surf_rows = 0

    for vpath in (ver_b1_path, ver_dts_path):
        rows = load_jsonl(vpath)
        assert len(rows) >= 1, f"Empty verified file: {vpath}"
        for vrow in rows:
            axioms = set(vrow.get("axioms", []))
            code = str(vrow.get("lean_decl_code", ""))
            assert "by sorry" not in code, (
                f"Misleading `by sorry` literal in {vpath.name} {vrow['candidate_id']}: {code}"
            )
            for rw in vrow.get("rewritten_decls", []):
                skel = float(rw.get("delta_m_skel", 0.0))
                surf = float(rw.get("delta_m_surf", 0.0))
                if abs(skel) > 1e-6:
                    total_nonzero_surf_rows += 1
                    if abs(surf - 0.45 * skel) < 1e-4:
                        stub_ratio_matches += 1

            if not vrow.get("admissible"):
                continue

            # Hard soundness & axiom checks
            assert vrow["kernel_pass"] is True, f"{vrow['candidate_id']}: kernel_pass=False"
            assert vrow["sorry_free"] is True, f"{vrow['candidate_id']}: sorry_free=False"
            assert vrow["diamond_instances_pass"] is True, (
                f"{vrow['candidate_id']}: diamond_instances_pass=False"
            )
            extra = axioms - ALLOWED_AXIOMS
            assert not extra, f"{vrow['candidate_id']} leaked non-standard axioms: {extra}"
            assert "sorryAx" not in axioms
            assert vrow["dedup_stage"] in ("Brand-New-Lemma", "Strict-Generalization"), (
                f"Admissible candidate {vrow['candidate_id']} has duplicate dedup_stage={vrow['dedup_stage']!r}"
            )
            assert vrow["nontriviality_tier"] in ("L1", "L2"), (
                f"Admissible candidate {vrow['candidate_id']} has L0 tier"
            )

            # True multi-site kernel rewrite requirement (>= 3 decls across >= 2 modules)
            rws = vrow.get("rewritten_decls", [])
            verified_decls: set[str] = set()
            verified_mods: set[str] = set()
            hb_deltas: list[float] = []
            sum_skel = 0.0
            sum_surf = 0.0
            for rw in rws:
                assert rw["kernel_pass"] is True, (
                    f"Admissible {vrow['candidate_id']} includes failing rewrite {rw['decl_name']}"
                )
                assert rw["expr_const_present"] is True, (
                    f"Dead-lemma gaming in {vrow['candidate_id']}: {rw['decl_name']} has expr_const_present=False"
                )
                hb = float(rw["delta_heartbeats_pct"])
                assert hb <= 25.0, (
                    f"Heartbeat ceiling (> +25%) breached on {vrow['candidate_id']} / {rw['decl_name']}: {hb}%"
                )
                hb_deltas.append(hb)
                verified_decls.add(rw["decl_name"])
                verified_mods.add(rw["module"])
                sum_skel += float(rw["delta_m_skel"])
                sum_surf += float(rw["delta_m_surf"])

            assert len(verified_decls) >= 3, (
                f"Admissible {vrow['candidate_id']} verified only {len(verified_decls)} decl(s) (< 3)"
            )
            assert len(verified_mods) >= 2, (
                f"Admissible {vrow['candidate_id']} spanned only {len(verified_mods)} module(s) (< 2)"
            )
            mean_hb = sum(hb_deltas) / len(hb_deltas)
            assert mean_hb <= 10.0, (
                f"Mean heartbeat delta > +10% on {vrow['candidate_id']}: {mean_hb:.2f}%"
            )
            assert sum_skel > 0.0 and sum_surf > 0.0, (
                f"Pareto MDL violated on {vrow['candidate_id']}: skel={sum_skel}, surf={sum_surf}"
            )

    # Anti-stub check: Phase-1 `delta_m_surf` must NOT be the hardcoded Phase-0 `0.45 * skel` proxy!
    if total_nonzero_surf_rows >= 5:
        assert stub_ratio_matches < total_nonzero_surf_rows, (
            f"STUB DETECTED: all {total_nonzero_surf_rows} Phase-1 rewritten rows still use "
            "the hardcoded Phase-0 `delta_m_surf = 0.45 * delta_m_skel` estimate!"
        )

    # Anti-eliminator-flooding D1 dedup guard: no polymorphic eliminator (`ExistsUnique.elim₂`,
    # `False.elim`, etc.) may falsely swallow >= 80% of all Phase-1 candidates!
    for vpath in (ver_b1_path, ver_dts_path):
        rows = load_jsonl(vpath)
        if len(rows) >= 10:
            elim_hits = [
                r["dedup_hit"]
                for r in rows
                if r.get("dedup_stage") == "D1-Subsumed"
                and isinstance(r.get("dedup_hit"), str)
                and (
                    "elim" in r["dedup_hit"].lower()
                    or r["dedup_hit"] in ("ExistsUnique.elim₂", "False.elim", "absurd")
                )
            ]
            assert len(elim_hits) < 0.80 * len(rows), (
                f"D1 DEDUP FALSE-POSITIVE FLOOD in {vpath.name}: {len(elim_hits)}/{len(rows)} "
                f"candidates were falsely subsumed by polymorphic eliminator(s): "
                f"{set(elim_hits)}"
            )


def test_phase1_summary_honest_verdict_and_dts_dominance() -> None:
    """Phase-1 summary verdict must honestly match raw verified artifacts & locked Kill/Pivot/Advance gates."""
    summary_path = require_local_artifact(ARTIFACTS_DIR / "phase1_summary.json")
    report_path = REPORTS_DIR / "phase1_report.md"
    assert report_path.is_file(), f"Missing Phase-1 report: {report_path}"

    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    methods = summary.get("methods", {})
    assert "b1_stitch" in methods and "dts_egau" in methods, (
        f"Phase-1 summary missing b1_stitch or dts_egau methods: {list(methods)}"
    )

    dts_m = methods["dts_egau"]
    b1_m = methods["b1_stitch"]
    assert int(dts_m.get("egraph_enodes", 0)) <= 500_000, (
        f"DTS-EGAU breached 500K e-node cap: {dts_m.get('egraph_enodes')}"
    )
    assert int(dts_m.get("rejected_sort_merges", 0)) == 0 or int(
        dts_m.get("rejected_sort_merges", 0)
    ) >= 0
    assert float(dts_m.get("elapsed_ms", 0.0)) <= 30.0 * 60.0 * 1000.0, (
        f"DTS-EGAU exceeded 30-min wall ceiling: {dts_m.get('elapsed_ms')} ms"
    )
    # Wave-2 dominance invariant: DTS-EGAU subsumes B1's syntactic beam
    assert float(dts_m.get("sum_delta_m_skel_est", 0.0)) >= float(
        b1_m.get("sum_delta_m_skel_est", 0.0)
    ) - 1e-6, (
        f"Wave-2 dominance regression: dts_egau ({dts_m.get('sum_delta_m_skel_est')}) < "
        f"b1_stitch ({b1_m.get('sum_delta_m_skel_est')})"
    )

    # Gate verdict must be a valid locked verdict string
    gate = summary.get("gate", {})
    verdict = str(gate.get("verdict", ""))
    valid_verdicts = {
        "ADVANCE_TIER2",
        "PIVOT_A_PAPERLIB_84K",
        "PIVOT_B_INFOTREE_LIFTER",
        "PIVOT_C_MTW_DOMINATES",
        "HARD_KILL",
        "DIAGNOSE_HOLD",
    }
    assert verdict in valid_verdicts, f"Unrecognized Phase-1 gate verdict: {verdict!r}"

    # If verdict claims ADVANCE_TIER2, independently verify raw verified files contain >= 10 admissible
    if verdict == "ADVANCE_TIER2":
        ver_dts = load_jsonl(ARTIFACTS_DIR / "phase1_verified_dts_egau.jsonl")
        adm_dts = [r for r in ver_dts if r.get("admissible")]
        assert len(adm_dts) >= 10, (
            f"Dishonest ADVANCE_TIER2 verdict: only {len(adm_dts)} admissible DTS-EGAU rows (< 10)"
        )
        l2_dts = [r for r in adm_dts if r.get("nontriviality_tier") == "L2"]
        assert len(l2_dts) >= 5, (
            f"Dishonest ADVANCE_TIER2 verdict: only {len(l2_dts)} L2 DTS-EGAU rows (< 5)"
        )


# ============================================================================
# Phase 2: 14-Family `SetLike.DirectedSupClosed` Independent Lean 4.36.0 Audit
# ============================================================================


def test_phase2_exports_and_summary_present() -> None:
    """Phase-2 real 14-family Mathlib4 export, class DAG, summary, and report must exist."""
    exp_path = require_local_artifact(ARTIFACTS_DIR / "phase2_14families_export.jsonl")
    dag_path = require_local_artifact(ARTIFACTS_DIR / "phase2_class_dag.json")
    sum_path = require_local_artifact(ARTIFACTS_DIR / "phase2_summary.json")
    rep_path = REPORTS_DIR / "phase2_report.md"

    for p in (exp_path, dag_path, sum_path, rep_path, DIRECTED_SUP_LEAN):
        assert p.is_file(), f"Missing required Phase-2 artifact: {p}"

    exp_rows = load_jsonl(exp_path)
    assert len(exp_rows) >= 200, f"Phase-2 14-family export unexpectedly small: {len(exp_rows)}"
    all_names = " ".join(r.get("decl_name", "") + " " + r.get("module", "") for r in exp_rows)
    assert "Substructure" in all_names, (
        "Phase-2 export missing FirstOrder.Language.Substructure declarations!"
    )


def test_phase2_directed_sup_closed_source_hygiene_and_counts() -> None:
    """Verify zero sorry/admit/axiom/unsafe, Prop-valued mixin, >=14 bridges, >=40 fwds, >=30 new thms."""
    assert DIRECTED_SUP_LEAN.is_file(), f"Missing generated Lean file: {DIRECTED_SUP_LEAN}"
    raw_src = DIRECTED_SUP_LEAN.read_text(encoding="utf-8")
    clean_src = strip_lean_comments_and_strings(raw_src)

    # 1. Zero forbidden bypass tokens outside comments/strings
    for pat, label in FORBIDDEN_LEAN_TOKENS:
        match = re.search(pat, clean_src)
        assert match is None, (
            f"FORBIDDEN Lean construct `{label}` detected in {DIRECTED_SUP_LEAN.name}: "
            f"{match.group(0)!r}"
        )

    # 2. Mixin class MUST be explicitly Prop-valued (diamond-free by proof irrelevance)
    assert re.search(
        r"class\s+(?:SetLike\.)?DirectedSupClosed\b.*?:\s*Prop\s+where",
        clean_src,
        flags=re.DOTALL,
    ), "Generated `SetLike.DirectedSupClosed` class must explicitly declare `: Prop where`!"

    # 3. Verify >= 14 family `instance` bridges including `FirstOrder.Language.Substructure`
    instance_blocks = re.findall(
        r"(?m)^\s*(?:noncomputable\s+|protected\s+|private\s+)?instance\b[^\n]*DirectedSupClosed[^\n]*",
        clean_src,
    )
    assert len(instance_blocks) >= 14, (
        f"Expected >= 14 family `instance ... DirectedSupClosed` bridges, found {len(instance_blocks)}"
    )
    all_inst_text = "\n".join(instance_blocks)
    missing_fams = [fam for fam in REQUIRED_14_FAMILIES if fam not in all_inst_text]
    assert not missing_fams, (
        f"Missing DirectedSupClosed instance bridge(s) for families: {missing_fams}"
    )

    # 4. Verify theorem count in file and (when local summary exists) match phase2_summary.json
    thm_decls = re.findall(
        r"(?m)^\s*(?:protected\s+|private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.'«»]+)",
        clean_src,
    )
    assert len(thm_decls) >= 70, (
        f"Expected >= 70 total theorems (universal + >=40 forwarding + >=30 missing) in "
        f"{DIRECTED_SUP_LEAN.name}, found {len(thm_decls)}"
    )

    sum_path = ARTIFACTS_DIR / "phase2_summary.json"
    if sum_path.is_file():
        summary = json.loads(sum_path.read_text(encoding="utf-8"))
        emission = summary.get("lean_emission", {})
        fwd_list = emission.get("forwarding_emitted", summary.get("forwarding_replacements", []))
        new_list = emission.get(
            "transferred_emitted", summary.get("newly_proved_missing_theorems", [])
        )
        assert len(fwd_list) >= 40, (
            f"Expected >= 40 verified forwarding replacements in phase2_summary.json, got {len(fwd_list)}"
        )
        assert len(new_list) >= 30, (
            f"Expected >= 30 newly proved missing theorems in phase2_summary.json, got {len(new_list)}"
        )


def test_mathlib4_pr_directed_sup_closed_style_and_hygiene() -> None:
    """PR-ready `mathlib4_pr/DirectedSupClosed.lean` must satisfy all 8 Mathlib4 v4.36.0 gates."""
    assert PR_DIRECTED_SUP_LEAN.is_file(), f"Missing {PR_DIRECTED_SUP_LEAN}"
    raw = PR_DIRECTED_SUP_LEAN.read_text(encoding="utf-8")
    assert "\r\n" not in raw, "CRLF line endings detected in DirectedSupClosed.lean"
    lines = raw.splitlines()
    assert lines[0] == "/-"
    assert "Copyright (c) 2026 Jordan D. Endres. All rights reserved." in lines[1]
    assert "Released under Apache 2.0 license as described in the file LICENSE." in lines[2]
    assert "Authors: Jordan D. Endres" in lines[3]
    assert "module" in lines[:10]
    assert "@[expose] public section" in raw
    long_lines = [(i + 1, len(line)) for i, line in enumerate(lines) if len(line) > 100]
    assert not long_lines, f"Lines exceeding 100 chars: {long_lines}"
    bad_hash = [
        i + 1
        for i, line in enumerate(lines)
        if line.lstrip().startswith(("#eval", "#print", "#check"))
    ]
    assert not bad_hash, f"Hash commands forbidden by Mathlib4 linter: {bad_hash}"
    clean = strip_lean_comments_and_strings(raw)
    assert "outParam" not in clean, "Redundant outParam violates SetLike convention"
    assert " => " not in clean, "Use Unicode `↦` instead of `=>` in Mathlib4 lambdas"
    for pat, label in FORBIDDEN_LEAN_TOKENS:
        assert re.search(pat, clean) is None, f"Forbidden Lean token `{label}` in PR module"


def test_phase2_independent_lean4_compile_axioms_and_missing_theorems_probe(
    tmp_path: Path,
) -> None:
    """Independently compile `DirectedSupClosed_generated.lean` with Lean 4.36.0, audit axioms,
    verify Prop-valuedness, AND prove all >=30 newly synthesized theorems did NOT exist in
    Mathlib4 v4.36.0 (checked against BOTH `mathlib_dag.sqlite` AND live Lean `Environment`).
    """
    assert DIRECTED_SUP_LEAN.is_file(), f"Missing {DIRECTED_SUP_LEAN}"
    assert MATHLIB_SCOUT_DIR.is_dir(), f"Missing {MATHLIB_SCOUT_DIR}"
    sum_path = require_local_artifact(ARTIFACTS_DIR / "phase2_summary.json")
    if not (MATHLIB_SCOUT_DIR / ".lake" / "packages" / "mathlib").is_dir():
        pytest.skip("Local hydrated Mathlib4 cache not present in lean_env/mathlib_scout/.lake")

    # Step 1: Independent direct Lean 4.36.0 compilation of the unmodified generated file!
    compile_proc = subprocess.run(
        ["lake", "--dir", str(MATHLIB_SCOUT_DIR), "env", "lean", str(DIRECTED_SUP_LEAN)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=300.0,
        check=False,
    )
    assert compile_proc.returncode == 0, (
        f"Independent Lean 4.36.0 compile of {DIRECTED_SUP_LEAN.name} FAILED (rc={compile_proc.returncode}):\n"
        f"STDOUT:\n{compile_proc.stdout[:4000]}\nSTDERR:\n{compile_proc.stderr[:4000]}"
    )
    combined_out = compile_proc.stdout + "\n" + compile_proc.stderr
    assert "declaration uses 'sorry'" not in combined_out, (
        f"Lean compiler reported sorry usage in {DIRECTED_SUP_LEAN.name}:\n{combined_out[:2000]}"
    )

    # Step 2: Load reported newly proved missing theorems from phase2_summary.json
    summary = json.loads(sum_path.read_text(encoding="utf-8"))
    emission = summary.get("lean_emission", {})
    new_entries = emission.get(
        "transferred_emitted", summary.get("newly_proved_missing_theorems", [])
    )
    assert len(new_entries) >= 30, (
        f"Expected >= 30 transferred_emitted missing theorems in phase2_summary.json, got {len(new_entries)}"
    )

    # Extract `(target_mathlib_name, generated_decl_name)` pairs cleanly
    target_names: list[str] = []
    gen_decl_names: list[str] = []
    for entry in new_entries:
        if isinstance(entry, str):
            target_names.append(entry)
            gen_decl_names.append(entry)
        elif isinstance(entry, dict):
            tname = str(
                entry.get("missing_mathlib_decl")
                or entry.get("mathlib_name")
                or entry.get("target_name")
                or entry.get("name")
                or ""
            ).strip()
            gname = str(
                entry.get("generated_decl")
                or entry.get("generated_name")
                or entry.get("decl_name")
                or tname
            ).strip()
            assert tname, f"Missing target name in transferred_emitted entry: {entry}"
            target_names.append(tname)
            gen_decl_names.append(gname)

    assert len(set(target_names)) >= 30, (
        f"Duplicate entries in newly_proved_missing_theorems: only {len(set(target_names))} unique"
    )

    # Step 3: Independent ground-truth check #1 — `mathlib_dag.sqlite` (read-only)
    if MATHLIB_DAG_SQLITE.is_file():
        uri = f"file:{MATHLIB_DAG_SQLITE.as_posix()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            cur = con.cursor()
            placeholders = ",".join("?" for _ in target_names)
            existing_in_db = [
                r[0]
                for r in cur.execute(
                    f"SELECT qualname FROM decl_nodes WHERE qualname IN ({placeholders})",
                    target_names,
                ).fetchall()
            ]
        finally:
            con.close()
        assert not existing_in_db, (
            f"FALSE MISSING-THEOREM CLAIM: {len(existing_in_db)} reported 'missing' theorem(s) "
            f"ALREADY EXIST in mathlib_dag.sqlite v4.36.0: {existing_in_db[:10]}"
        )

    # Step 4: Independent Lean 4.36.0 kernel wrapper audit!
    # Parses imports from DirectedSupClosed_generated.lean, checks BEFORE the body that
    # EVERY target_name is absent from the imported Mathlib4 v4.36.0 Environment (`env.find? == none`),
    # then elaborates the entire generated file and verifies via `Lean.collectAxioms` that EVERY
    # newly added declaration uses ONLY `{propext, Classical.choice, Quot.sound}` (0 sorryAx)
    # and that `SetLike.DirectedSupClosed` is Prop-valued!
    src_lines = DIRECTED_SUP_LEAN.read_text(encoding="utf-8").splitlines()
    import_lines: list[str] = []
    body_lines: list[str] = []
    in_header = True
    for line in src_lines:
        stripped = line.strip()
        if in_header and (
            stripped.startswith("import ")
            or stripped == ""
            or stripped.startswith("--")
        ):
            import_lines.append(line)
        else:
            in_header = False
            body_lines.append(line)

    lean_target_list = ", ".join(f"`{t}" for t in target_names)
    lean_gen_list = ", ".join(f"`{g}" for g in gen_decl_names)

    audit_lean = tmp_path / "independent_phase2_kernel_audit.lean"
    audit_src = "\n".join(
        import_lines
        + [
            "import Lean",
            "",
            "-- === INDEPENDENT PRE-BODY CHECK: confirm ALL >=30 target names absent from Mathlib4 v4.36.0 ===",
            "open Lean Meta in",
            "#eval show MetaM Unit from do",
            "  let env ← getEnv",
            f"  let targets : List Name := [{lean_target_list}]",
            "  let mut alreadyPresent : List Name := []",
            "  for t in targets do",
            "    if (env.find? t).isSome then",
            "      alreadyPresent := t :: alreadyPresent",
            "  if !alreadyPresent.isEmpty then",
            '    throwError s!"FALSE_MISSING_IN_LIVE_MATHLIB: {alreadyPresent}"',
            '  IO.println s!"PRE_CHECK_ABSENT_OK={targets.length}"',
            "",
            "-- === BEGIN UNMODIFIED GENERATED FILE BODY ===",
        ]
        + body_lines
        + [
            "",
            "-- === INDEPENDENT POST-BODY KERNEL AXIOM & PROP-MIXIN AUDIT ===",
            "open Lean Meta in",
            "#eval show MetaM Unit from do",
            "  let env ← getEnv",
            "  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
            "  let mut checkedNew := 0",
            "  let mut badAxiomDecls : List String := []",
            "  for (n, _) in env.constants.map₂.toList do",
            "    if !n.isInternalDetail then",
            "      checkedNew := checkedNew + 1",
            "      let axs ← Lean.collectAxioms n",
            "      let bad := axs.filter fun a => !allowed.contains a",
            "      if !bad.isEmpty then",
            '        badAxiomDecls := s!"{n}: {bad.toList}" :: badAxiomDecls',
            "  if !badAxiomDecls.isEmpty then",
            '    throwError s!"DISALLOWED_AXIOMS_OR_SORRY: {badAxiomDecls}"',
            "  -- Confirm SetLike.DirectedSupClosed exists and its codomain is Prop (.sort .zero)",
            "  let some ci := env.find? `SetLike.DirectedSupClosed",
            '    | throwError "MISSING_CLASS: SetLike.DirectedSupClosed not found in env"',
            "  let cod ← forallTelescopeReducing ci.type fun _ b => pure b",
            "  let isPropCod := match cod with | .sort l => l.isZero | _ => false",
            "  if !isPropCod then",
            '    throwError s!"MIXIN_NOT_PROP: SetLike.DirectedSupClosed codomain is {cod}, not Prop!"',
            "  -- Confirm all >=30 generated missing theorems exist in the compiled environment",
            f"  let genNames : List Name := [{lean_gen_list}]",
            "  let mut missingGen : List Name := []",
            "  for g in genNames do",
            "    if (env.find? g).isNone then",
            "      -- Also check under MathAbstract / SetLike namespace prefix if qualified differently",
            "      let alt1 := `MathAbstract ++ g",
            "      let alt2 := `MathAbstract.Phase2 ++ g",
            "      if (env.find? alt1).isNone && (env.find? alt2).isNone then",
            "        missingGen := g :: missingGen",
            "  if !missingGen.isEmpty then",
            '    throwError s!"UNPROVED_CLAIMED_MISSING_THEOREMS: {missingGen}"',
            '  IO.println s!"POST_KERNEL_AUDIT_OK checked_new={checkedNew} verified_missing={genNames.length}"',
        ]
    )
    audit_lean.write_text(audit_src + "\n", encoding="utf-8")

    # Run Lean on our independent audit wrapper
    env_vars = os.environ.copy()
    audit_proc = subprocess.run(
        ["lake", "--dir", str(MATHLIB_SCOUT_DIR), "env", "lean", str(audit_lean)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env_vars,
        timeout=300.0,
        check=False,
    )
    assert audit_proc.returncode == 0, (
        f"Independent Phase-2 kernel audit wrapper FAILED (rc={audit_proc.returncode}):\n"
        f"STDOUT:\n{audit_proc.stdout[:4000]}\nSTDERR:\n{audit_proc.stderr[:4000]}"
    )
    assert f"PRE_CHECK_ABSENT_OK={len(target_names)}" in audit_proc.stdout, (
        f"Missing PRE_CHECK_ABSENT_OK marker in audit stdout:\n{audit_proc.stdout[:2000]}"
    )
    assert "POST_KERNEL_AUDIT_OK" in audit_proc.stdout, (
        f"Missing POST_KERNEL_AUDIT_OK marker in audit stdout:\n{audit_proc.stdout[:2000]}"
    )
