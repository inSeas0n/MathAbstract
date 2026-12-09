"""Deterministic Phase-0/1/2 gate audits, strict axiom checks, HiGHS MILP, & Kill/Go oracle.

Verifies:
1. Schema conformance of all live Phase-0 JSONL artifacts (`contracts/ir_schema.md` §4/§6/§7).
2. Strict zero-sorry + foundational axiom allowlist (`{propext, Classical.choice, Quot.sound}`,
   ZERO PaperLib megatheorem exemptions) across all verified Phase-0 outputs.
3. Independent deterministic verification of the Phase-0 `(C1.5)` >= 80% boilerplate
   false-positive reduction gate directly from raw candidate/export JSONLs.
4. Exact Tier-1 Kill / Pivot-A / Pivot-B / Pivot-C / Advance decision logic boundary oracle.
5. HiGHS MILP global non-overlapping selector beats greedy & rejects negative `ΔM_surf` traps.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import pytest

from tests.conftest import (
    ALLOWED_AXIOMS,
    ARTIFACTS_DIR,
    load_jsonl,
    parse_sexp,
    require_local_artifact,
)

REQUIRED_EXPORT_KEYS: frozenset[str] = frozenset(
    {
        "decl_name",
        "module",
        "kind",
        "is_prop",
        "is_private",
        "is_to_dual_or_additive_twin",
        "twin_source",
        "level_params",
        "type_telescope",
        "stmt_raw_sexp",
        "stmt_norm_sexp",
        "proof_raw_dag_nodes",
        "proof_raw_tree_nodes",
        "proof_c0_c4_sexp",
        "proof_c0_c4_dag_nodes",
        "proof_no_c15_sexp",
        "proof_no_c15_dag_nodes",
        "boilerplate_collapsed_nodes",
        "cert_leaves",
        "used_consts",
        "surface_tokens_raw",
        "surface_tokens_clean",
        "heartbeats_clean",
        "info_spans",
    }
)

REQUIRED_CANDIDATE_KEYS: frozenset[str] = frozenset(
    {
        "candidate_id",
        "method",
        "track",
        "pattern_sexp",
        "type_sexp",
        "arity",
        "slots",
        "required_classes",
        "matched_decls",
        "pattern_bits",
        "delta_m_skel_est",
        "support_decls",
        "support_modules",
        "is_boilerplate_pattern",
    }
)

REQUIRED_VERIFIED_KEYS: frozenset[str] = frozenset(
    {
        "candidate_id",
        "method",
        "lean_decl_code",
        "weakened_classes",
        "diamond_instances_pass",
        "kernel_pass",
        "sorry_free",
        "axioms",
        "dedup_stage",
        "dedup_hit",
        "rewritten_decls",
        "holdout_in_hits",
        "holdout_ood_hits",
        "transferred_theorems",
        "nontriviality_tier",
        "admissible",
        "reject_reason",
    }
)


# ---------------------------------------------------------------------------
# Reference locked Tier-1 Kill / Pivot / Advance gate evaluator (board #12)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Tier1GateMetrics:
    kernel_soundness_rate: float
    sorry_count: int
    disallowed_axiom_count: int
    dedup_leak_count: int
    mean_heartbeat_delta_pct: float
    max_heartbeat_delta_pct: float
    stitch_missed_count: int
    stitch_missed_l2_count: int
    delta_m_skel_disc_rel_over_b1_pct: float
    delta_m_skel_disc_abs_over_b1_pct: float
    delta_m_surf_disc_rel_over_b1_pct: float
    b1_share_of_dts_lift_pct: float
    holdout_in_transfer_count: int
    holdout_in_beats_b1_skel: bool
    holdout_ood_transfer_count: int
    wall_clock_minutes: float
    peak_rss_gib: float
    top_candidate_rejection_rate_pct: float
    surface_patch_opacity_failure: bool = False


def evaluate_tier1_gate(m: Tier1GateMetrics) -> str:
    """Exact deterministic decision function locked in adversary #12 & math-architect #11."""
    # 1. Hard Kill gates first
    if m.wall_clock_minutes > 60.0 or m.peak_rss_gib > 32.0:
        return "HARD_KILL"
    if m.top_candidate_rejection_rate_pct > 80.0:
        return "HARD_KILL"
    if (
        m.stitch_missed_l2_count < 2
        and m.delta_m_skel_disc_rel_over_b1_pct < 10.0
        and m.holdout_in_transfer_count == 0
    ):
        return "HARD_KILL"

    # 2. Soundness hard prerequisite for ADVANCE / PIVOT
    sound = (
        m.kernel_soundness_rate == 1.0
        and m.sorry_count == 0
        and m.disallowed_axiom_count == 0
        and m.dedup_leak_count == 0
        and m.mean_heartbeat_delta_pct <= 10.0
        and m.max_heartbeat_delta_pct <= 25.0
    )
    if not sound:
        return "HARD_KILL"

    # 3. Check ADVANCE (all required)
    skel_beats_b1 = (
        m.delta_m_skel_disc_rel_over_b1_pct >= 30.0
        or m.delta_m_skel_disc_abs_over_b1_pct >= 1.5
    )
    surf_beats_b1 = m.delta_m_surf_disc_rel_over_b1_pct >= 25.0
    ho_transfer_ratio = (
        m.holdout_in_transfer_count / m.stitch_missed_count
        if m.stitch_missed_count > 0
        else 0.0
    )
    compute_ok = m.wall_clock_minutes <= 30.0 and m.peak_rss_gib <= 16.0

    if (
        m.stitch_missed_count >= 10
        and m.stitch_missed_l2_count >= 5
        and skel_beats_b1
        and surf_beats_b1
        and m.holdout_in_transfer_count >= 3
        and ho_transfer_ratio >= 0.30
        and m.holdout_in_beats_b1_skel
        and m.holdout_ood_transfer_count >= 1
        and compute_ok
    ):
        return "ADVANCE"

    # 4. Structured Diagnostic Pivots
    if m.b1_share_of_dts_lift_pct >= 85.0:
        return "PIVOT_C"
    if (
        m.stitch_missed_l2_count >= 10
        and skel_beats_b1
        and not surf_beats_b1
        and m.surface_patch_opacity_failure
    ):
        return "PIVOT_B"
    if (
        m.delta_m_skel_disc_rel_over_b1_pct > 0.0
        and 2 <= m.stitch_missed_count <= 9
        and m.stitch_missed_l2_count < 5
    ):
        return "PIVOT_A"

    return "PIVOT_DIAGNOSE"


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


def test_phase0_artifacts_strict_schema_conformance(
    phase0_export_rows: list[dict[str, Any]],
) -> None:
    """Every Phase-0 export, candidate, and verified JSONL row must match `contracts/ir_schema.md`."""
    for row in phase0_export_rows[:200]:
        missing = REQUIRED_EXPORT_KEYS - set(row.keys())
        assert not missing, f"Export row {row.get('decl_name')} missing keys: {missing}"
        if row["stmt_norm_sexp"]:
            parse_sexp(row["stmt_norm_sexp"])
        if row["proof_c0_c4_sexp"]:
            parse_sexp(row["proof_c0_c4_sexp"])

    required_methods = ("no_c15_stitch", "b0_stitch", "b1_stitch", "b2_lgg", "dts_egau")
    for method in required_methods:
        cpath = ARTIFACTS_DIR / f"phase0_candidates_{method}.jsonl"
        assert cpath.is_file(), f"Missing Phase-0 candidate artifact: {cpath}"
        crows = load_jsonl(cpath)
        for crow in crows:
            missing = REQUIRED_CANDIDATE_KEYS - set(crow.keys())
            assert not missing, f"Candidate {crow.get('candidate_id')} in {cpath.name} missing: {missing}"
            assert crow["method"] == method
            parse_sexp(crow["pattern_sexp"])
            assert int(crow["arity"]) <= 6

    ver_files = sorted(ARTIFACTS_DIR.glob("phase0_verified_*.jsonl"))
    assert len(ver_files) >= 1, (
        f"Expected at least 1 Phase-0 verified output in {ARTIFACTS_DIR}"
    )
    for vpath in ver_files:
        for vrow in load_jsonl(vpath):
            missing = REQUIRED_VERIFIED_KEYS - set(vrow.keys())
            assert not missing, (
                f"Verified row {vrow.get('candidate_id')} in {vpath.name} missing: {missing}"
            )


def test_phase0_strict_zero_sorry_and_foundational_axioms() -> None:
    """Every admissible Phase-0 verified abstraction must pass strict kernel, sorry & axiom gates."""
    ver_files = sorted(ARTIFACTS_DIR.glob("phase0_verified_*.jsonl"))
    if not ver_files:
        pytest.skip("Local Phase-0 verified artifacts not present (gitignored)")

    for vpath in ver_files:
        for vrow in load_jsonl(vpath):
            axioms = set(vrow.get("axioms", []))
            if vrow.get("admissible"):
                assert vrow["kernel_pass"] is True, f"{vrow['candidate_id']}: kernel_pass=False"
                assert vrow["sorry_free"] is True, f"{vrow['candidate_id']}: sorry_free=False"
                assert vrow["diamond_instances_pass"] is True, (
                    f"{vrow['candidate_id']}: diamond_instances_pass=False"
                )
                extra_axioms = axioms - ALLOWED_AXIOMS
                assert not extra_axioms, (
                    f"{vrow['candidate_id']} leaked disallowed axiom(s): {extra_axioms}"
                )
                assert "sorryAx" not in axioms, f"{vrow['candidate_id']} uses sorryAx!"
                assert vrow["nontriviality_tier"] in ("L1", "L2"), (
                    f"Admissible candidate {vrow['candidate_id']} has trivial tier "
                    f"{vrow['nontriviality_tier']!r}"
                )
                for rw in vrow.get("rewritten_decls", []):
                    assert rw["kernel_pass"] is True, (
                        f"Rewritten decl {rw['decl_name']} failed kernel_pass"
                    )
                    assert rw["expr_const_present"] is True, (
                        f"Dead-lemma gaming: {vrow['candidate_id']} absent from rewritten "
                        f"`{rw['decl_name']}` kernel Expr!"
                    )
                    assert float(rw["delta_heartbeats_pct"]) <= 25.0, (
                        f"Heartbeat regression > +25% on {rw['decl_name']}: "
                        f"{rw['delta_heartbeats_pct']}%"
                    )


def test_phase0_c15_boilerplate_fp_reduction_gate() -> None:
    """Independently verify (C1.5) achieves >= 80% boilerplate false-positive reduction in Phase 0."""
    no_c15_path = require_local_artifact(ARTIFACTS_DIR / "phase0_candidates_no_c15_stitch.jsonl")
    c15_path = require_local_artifact(ARTIFACTS_DIR / "phase0_candidates_b0_stitch.jsonl")

    no_c15_cands = load_jsonl(no_c15_path)
    c15_cands = load_jsonl(c15_path)

    bp_before = sum(1 for c in no_c15_cands if bool(c.get("is_boilerplate_pattern")))
    bp_after = sum(1 for c in c15_cands if bool(c.get("is_boilerplate_pattern")))

    assert bp_before > 0, (
        "Expected `no_c15_stitch` baseline to exhibit > 0 elaboration boilerplate patterns "
        "on raw Std proofs so the (C1.5) reduction gate is non-vacuous"
    )
    reduction = 1.0 - (bp_after / bp_before)
    assert reduction >= 0.80, (
        f"Phase-0 (C1.5) boilerplate FP reduction gate FAILED: "
        f"bp_before={bp_before}, bp_after={bp_after}, reduction={reduction:.1%} (< 80%)"
    )


def test_tier1_kill_pivot_advance_boundary_invariants() -> None:
    """Verify exact sharpness of every ADVANCE, PIVOT-A/B/C, and HARD_KILL boundary."""
    base_advance = Tier1GateMetrics(
        kernel_soundness_rate=1.0,
        sorry_count=0,
        disallowed_axiom_count=0,
        dedup_leak_count=0,
        mean_heartbeat_delta_pct=4.5,
        max_heartbeat_delta_pct=18.0,
        stitch_missed_count=10,
        stitch_missed_l2_count=5,
        delta_m_skel_disc_rel_over_b1_pct=30.0,
        delta_m_skel_disc_abs_over_b1_pct=1.8,
        delta_m_surf_disc_rel_over_b1_pct=25.0,
        b1_share_of_dts_lift_pct=60.0,
        holdout_in_transfer_count=3,
        holdout_in_beats_b1_skel=True,
        holdout_ood_transfer_count=1,
        wall_clock_minutes=22.0,
        peak_rss_gib=11.0,
        top_candidate_rejection_rate_pct=20.0,
    )
    assert evaluate_tier1_gate(base_advance) == "ADVANCE"

    # Mutate each required ADVANCE boundary just below threshold -> must NOT return ADVANCE
    assert evaluate_tier1_gate(Tier1GateMetrics(**{**base_advance.__dict__, "stitch_missed_count": 9})) != "ADVANCE"
    assert evaluate_tier1_gate(Tier1GateMetrics(**{**base_advance.__dict__, "stitch_missed_l2_count": 4})) != "ADVANCE"
    assert evaluate_tier1_gate(
        Tier1GateMetrics(**{**base_advance.__dict__, "delta_m_skel_disc_rel_over_b1_pct": 29.9, "delta_m_skel_disc_abs_over_b1_pct": 1.4})
    ) != "ADVANCE"
    assert evaluate_tier1_gate(
        Tier1GateMetrics(**{**base_advance.__dict__, "delta_m_surf_disc_rel_over_b1_pct": 24.9})
    ) != "ADVANCE"
    assert evaluate_tier1_gate(Tier1GateMetrics(**{**base_advance.__dict__, "holdout_in_transfer_count": 2})) != "ADVANCE"
    assert evaluate_tier1_gate(Tier1GateMetrics(**{**base_advance.__dict__, "holdout_ood_transfer_count": 0})) != "ADVANCE"
    assert evaluate_tier1_gate(Tier1GateMetrics(**{**base_advance.__dict__, "mean_heartbeat_delta_pct": 10.1})) == "HARD_KILL"
    assert evaluate_tier1_gate(Tier1GateMetrics(**{**base_advance.__dict__, "sorry_count": 1})) == "HARD_KILL"
    assert evaluate_tier1_gate(Tier1GateMetrics(**{**base_advance.__dict__, "dedup_leak_count": 1})) == "HARD_KILL"

    # Explicit Pivot-A / Pivot-B / Pivot-C / Hard-Kill regimes
    assert evaluate_tier1_gate(
        Tier1GateMetrics(**{**base_advance.__dict__, "stitch_missed_count": 5, "stitch_missed_l2_count": 3})
    ) == "PIVOT_A"
    assert evaluate_tier1_gate(
        Tier1GateMetrics(
            **{
                **base_advance.__dict__,
                "stitch_missed_l2_count": 10,
                "delta_m_surf_disc_rel_over_b1_pct": -5.0,
                "surface_patch_opacity_failure": True,
            }
        )
    ) == "PIVOT_B"
    assert evaluate_tier1_gate(
        Tier1GateMetrics(
            **{
                **base_advance.__dict__,
                "stitch_missed_count": 6,
                "b1_share_of_dts_lift_pct": 87.5,
            }
        )
    ) == "PIVOT_C"
    assert evaluate_tier1_gate(
        Tier1GateMetrics(
            **{
                **base_advance.__dict__,
                "stitch_missed_count": 1,
                "stitch_missed_l2_count": 1,
                "delta_m_skel_disc_rel_over_b1_pct": 5.0,
                "holdout_in_transfer_count": 0,
            }
        )
    ) == "HARD_KILL"
    assert evaluate_tier1_gate(
        Tier1GateMetrics(**{**base_advance.__dict__, "wall_clock_minutes": 61.0})
    ) == "HARD_KILL"
    assert evaluate_tier1_gate(
        Tier1GateMetrics(**{**base_advance.__dict__, "peak_rss_gib": 33.0})
    ) == "HARD_KILL"
    assert evaluate_tier1_gate(
        Tier1GateMetrics(**{**base_advance.__dict__, "top_candidate_rejection_rate_pct": 81.0})
    ) == "HARD_KILL"


def test_highs_milp_beats_greedy_and_rejects_negative_surface_mdl() -> None:
    """`mathabstract.mdl_milp` HiGHS selector must find global non-overlapping optimum & enforce Pareto."""
    from mathabstract.mdl_milp import evaluate_phase1_gate, select_optimal_library_milp

    def _make_verified_cand(
        cid: str,
        sites: list[tuple[str, str]],
        delta_skel_each: float,
        delta_surf_each: float,
        hb_pct: float = 1.0,
    ) -> dict[str, Any]:
        return {
            "candidate_id": cid,
            "method": "dts_egau",
            "lean_decl_code": f"theorem {cid} : True := trivial",
            "weakened_classes": [],
            "diamond_instances_pass": True,
            "kernel_pass": True,
            "sorry_free": True,
            "axioms": ["propext"],
            "dedup_stage": "Brand-New-Lemma",
            "dedup_hit": None,
            "rewritten_decls": [
                {
                    "decl_name": dname,
                    "module": mod,
                    "kernel_pass": True,
                    "expr_const_present": True,
                    "delta_m_skel": delta_skel_each,
                    "delta_m_surf": delta_surf_each,
                    "delta_heartbeats_pct": hb_pct,
                }
                for dname, mod in sites
            ],
            "holdout_in_hits": [],
            "holdout_ood_hits": [],
            "transferred_theorems": [],
            "nontriviality_tier": "L2",
            "admissible": True,
            "reject_reason": None,
        }

    # Conflicting non-overlapping global optimization problem:
    # - A covers 4 shared sites across 2 modules: total delta_skel=60, delta_surf=24 (greedy trap!)
    # - B1 covers 3 sites (sharing d1 with A): total delta_skel=48, delta_surf=21
    # - B2 covers 3 disjoint sites (sharing d2 with A): total delta_skel=48, delta_surf=21
    #   => {B1, B2} has total delta_skel=96 > 60 (beats greedy A)!
    # - C covers 3 disjoint sites with delta_skel=600, delta_surf=-30 (Pareto-inadmissible!)
    candidates = [
        _make_verified_cand(
            "A_greedy_trap",
            [("d1", "Mod1"), ("d2", "Mod2"), ("d3", "Mod1"), ("d4", "Mod2")],
            delta_skel_each=15.0,
            delta_surf_each=6.0,
        ),
        _make_verified_cand(
            "B1_opt",
            [("d1", "Mod1"), ("b1_x", "Mod2"), ("b1_y", "Mod1")],
            delta_skel_each=16.0,
            delta_surf_each=7.0,
        ),
        _make_verified_cand(
            "B2_opt",
            [("d2", "Mod2"), ("b2_x", "Mod1"), ("b2_y", "Mod2")],
            delta_skel_each=16.0,
            delta_surf_each=7.0,
        ),
        _make_verified_cand(
            "C_neg_surf_trap",
            [("c1", "Mod1"), ("c2", "Mod2"), ("c3", "Mod1")],
            delta_skel_each=200.0,
            delta_surf_each=-10.0,
        ),
    ]

    res = select_optimal_library_milp(candidates, require_surface_gain=True)
    assert res["status"] == "optimal", f"HiGHS MILP failed to reach optimal status: {res}"
    selected_ids = set(res["selected_ids"])
    assert selected_ids == {"B1_opt", "B2_opt"}, (
        f"HiGHS MILP failed global Pareto non-overlapping test: expected {{B1_opt, B2_opt}}, "
        f"got {selected_ids} (full result: {res})"
    )

    # Also cross-check production `evaluate_phase1_gate` on ADVANCE / PIVOT-C / HARD_KILL
    adv = evaluate_phase1_gate(
        stitch_missed_total=10,
        stitch_missed_l2=5,
        dts_skel_disc=1300.0,
        b1_skel_disc=1000.0,
        dts_surf_disc=625.0,
        b1_surf_disc=500.0,
        ho_in_transfers=3,
        ho_ood_transfers=1,
        dts_skel_ho=300.0,
        b1_skel_ho=150.0,
        kernel_soundness_pct=100.0,
        dedup_leaks=0,
        mean_hb_pct=4.0,
        max_hb_pct=15.0,
        wall_minutes=20.0,
        peak_rss_gib=10.0,
        top_candidate_reject_rate=0.2,
    )
    assert adv["verdict"] == "ADVANCE_TIER2", adv

    piv_c = evaluate_phase1_gate(
        stitch_missed_total=6,
        stitch_missed_l2=3,
        dts_skel_disc=1000.0,
        b1_skel_disc=880.0,
        dts_surf_disc=500.0,
        b1_surf_disc=450.0,
        ho_in_transfers=2,
        ho_ood_transfers=1,
        dts_skel_ho=200.0,
        b1_skel_ho=190.0,
        kernel_soundness_pct=100.0,
        dedup_leaks=0,
        mean_hb_pct=3.0,
        max_hb_pct=10.0,
        wall_minutes=18.0,
        peak_rss_gib=9.0,
        top_candidate_reject_rate=0.2,
    )
    assert piv_c["verdict"] == "PIVOT_C_MTW_DOMINATES", piv_c

    kill = evaluate_phase1_gate(
        stitch_missed_total=1,
        stitch_missed_l2=1,
        dts_skel_disc=1050.0,
        b1_skel_disc=1000.0,
        dts_surf_disc=510.0,
        b1_surf_disc=500.0,
        ho_in_transfers=0,
        ho_ood_transfers=0,
        dts_skel_ho=0.0,
        b1_skel_ho=0.0,
        kernel_soundness_pct=100.0,
        dedup_leaks=0,
        mean_hb_pct=3.0,
        max_hb_pct=10.0,
        wall_minutes=18.0,
        peak_rss_gib=9.0,
        top_candidate_reject_rate=0.2,
    )
    assert kill["verdict"] == "HARD_KILL", kill
