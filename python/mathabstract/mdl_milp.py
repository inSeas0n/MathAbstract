"""Frozen Dual-Channel Empirical MDL Code Tables (P_0, P_surf), Exact HiGHS MILP Global Selector,
and Deterministic Phase-0 / Phase-1 Kill-Pivot-Advance Gate Evaluator.
"""

from __future__ import annotations

import math
import re
from collections import Counter
from dataclasses import dataclass
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

STANDARD_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
ALLOWED_NOVEL_STAGES: frozenset[str] = frozenset(
    {"Brand-New-Lemma", "Strict-Generalization", "Promoted-Private-Helper"}
)

# Lean 4 lexical tokenizer matching arXiv:2611.31762 (strips comments/whitespace)
_TOKEN_RE = re.compile(
    r'"(?:\\.|[^"\\])*"|[A-Za-z_][A-Za-z0-9_.\'?!]*|[0-9]+|:=|=>|->|<-|↔|→|←|∀|∃|λ|≤|≥|≠|∧|∨|¬|⊔|⊓|⊤|⊥|[^\s]'
)


def strip_lean_comments(src: str) -> str:
    """Strip nested Lean `/- ... -/` block comments and `-- ...` line comments cleanly."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif src[i : i + 2] == "/-":
            depth = 1
            i += 2
        elif src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def tokenize_lean_surface(src: str) -> list[str]:
    return [str(m.group(0)) for m in _TOKEN_RE.finditer(strip_lean_comments(src))]


class FrozenSurfaceCodeTable:
    """Frozen empirical surface-token code table P_surf (computed ONCE post-local-cleanup)."""

    def __init__(self, docs: list[str]) -> None:
        counts: Counter[str] = Counter()
        for doc in docs:
            counts.update(tokenize_lean_surface(doc))
        total = max(1, sum(counts.values()))
        self.vocab_size = max(16, len(counts))
        self.default_bits = max(4.0, math.log2(self.vocab_size))
        self.token_bits: dict[str, float] = {
            tok: max(0.5, min(24.0, -math.log2(cnt / total))) for tok, cnt in counts.items()
        }

    def new_ident_bits(self, k_index: int) -> float:
        return math.log2(self.vocab_size + max(1, k_index))

    def doc_bits(self, src: str) -> float:
        return sum(self.token_bits.get(tok, self.default_bits) for tok in tokenize_lean_surface(src))


@dataclass
class AdmissibilityCheck:
    admissible: bool
    reject_reason: str | None
    delta_m_skel: float
    delta_m_surf: float
    mean_hb_pct: float
    max_hb_pct: float
    transferred_count: int


def check_candidate_admissibility(
    verified: dict[str, Any],
    require_surface_gain: bool = True,
    max_hb_pct_limit: float = 25.0,
    mean_hb_pct_limit: float = 10.0,
) -> AdmissibilityCheck:
    """Enforce all 6 hard admissibility gates on a verified candidate (`contracts/ir_schema.md` §7)."""
    if not verified.get("kernel_pass", False):
        return AdmissibilityCheck(False, "kernel_fail", 0.0, 0.0, 0.0, 0.0, 0)
    if not verified.get("sorry_free", False):
        return AdmissibilityCheck(False, "contains_sorry", 0.0, 0.0, 0.0, 0.0, 0)
    if not verified.get("diamond_instances_pass", False):
        return AdmissibilityCheck(False, "diamond_instances_fail", 0.0, 0.0, 0.0, 0.0, 0)

    axioms = set(verified.get("axioms", []))
    bad_axioms = axioms - STANDARD_AXIOMS
    if bad_axioms:
        return AdmissibilityCheck(
            False, f"nonstandard_axioms:{','.join(sorted(bad_axioms))}", 0.0, 0.0, 0.0, 0.0, 0
        )

    dedup_stage = verified.get("dedup_stage", "")
    if dedup_stage not in ALLOWED_NOVEL_STAGES:
        return AdmissibilityCheck(False, f"dedup_reject:{dedup_stage}", 0.0, 0.0, 0.0, 0.0, 0)

    if verified.get("nontriviality_tier", "L0") == "L0":
        return AdmissibilityCheck(False, "trivial_L0", 0.0, 0.0, 0.0, 0.0, 0)

    rewritten = verified.get("rewritten_decls", [])
    if not rewritten:
        return AdmissibilityCheck(False, "no_rewritten_decls", 0.0, 0.0, 0.0, 0.0, 0)

    good_rewrites = [
        r
        for r in rewritten
        if r.get("kernel_pass", False) and r.get("expr_const_present", False)
    ]
    if len(good_rewrites) < 3:
        return AdmissibilityCheck(False, "insufficient_verified_support", 0.0, 0.0, 0.0, 0.0, 0)
    distinct_mods = {r.get("module", "") for r in good_rewrites}
    if len(distinct_mods) < 2:
        return AdmissibilityCheck(False, "insufficient_module_span", 0.0, 0.0, 0.0, 0.0, 0)

    hb_vals = [float(r.get("delta_heartbeats_pct", 0.0)) for r in good_rewrites]
    max_hb = max(hb_vals) if hb_vals else 0.0
    mean_hb = sum(hb_vals) / max(1, len(hb_vals))
    if max_hb > max_hb_pct_limit or mean_hb > mean_hb_pct_limit:
        return AdmissibilityCheck(
            False,
            f"heartbeat_exceeded:mean={mean_hb:.1f}%,max={max_hb:.1f}%",
            0.0,
            0.0,
            mean_hb,
            max_hb,
            0,
        )

    delta_skel = sum(float(r.get("delta_m_skel", 0.0)) for r in good_rewrites)
    delta_surf = sum(float(r.get("delta_m_surf", 0.0)) for r in good_rewrites)
    if delta_skel <= 0.0:
        return AdmissibilityCheck(False, "nonpositive_delta_m_skel", delta_skel, delta_surf, mean_hb, max_hb, 0)
    if require_surface_gain and delta_surf <= 0.0:
        return AdmissibilityCheck(False, "nonpositive_delta_m_surf", delta_skel, delta_surf, mean_hb, max_hb, 0)

    t_new = len(verified.get("transferred_theorems", []))
    return AdmissibilityCheck(True, None, delta_skel, delta_surf, mean_hb, max_hb, t_new)


def select_optimal_library_milp(
    verified_candidates: list[dict[str, Any]],
    lambda_xfer: float = 20.0,
    lambda_tc: float = 0.5,
    require_surface_gain: bool = True,
) -> dict[str, Any]:
    """Exact global non-overlapping library selector via `scipy.optimize.milp` (HiGHS).

    Maximizes:
        sum_k (delta_M_skel(k) + lambda_xfer * |T_new(k)| - lambda_tc * max(0, mean_hb_pct(k))) * x_k
    subject to:
      - hard admissibility (`delta_M_skel > 0`, `delta_M_surf > 0`, kernel/axiom/diamond/dedup/heartbeat pass)
      - non-overlapping declaration rewrite packing (`sum_{k covering d} x_k <= 1` for every decl `d`).
    """
    eligible: list[tuple[dict[str, Any], AdmissibilityCheck]] = []
    rejected: list[dict[str, Any]] = []
    for cand in verified_candidates:
        chk = check_candidate_admissibility(cand, require_surface_gain=require_surface_gain)
        if chk.admissible:
            eligible.append((cand, chk))
        else:
            rejected.append(
                {
                    "candidate_id": cand.get("candidate_id"),
                    "reject_reason": chk.reject_reason,
                }
            )

    if not eligible:
        return {
            "status": "empty",
            "selected_ids": [],
            "selected_count": 0,
            "total_objective": 0.0,
            "total_delta_m_skel": 0.0,
            "total_delta_m_surf": 0.0,
            "total_transferred": 0,
            "rejected": rejected,
        }

    k_count = len(eligible)
    # Build objective vector c (HiGHS minimizes c @ x, so negate utility)
    utilities = np.zeros(k_count, dtype=np.float64)
    decl_to_cands: dict[str, list[int]] = {}

    for idx, (cand, chk) in enumerate(eligible):
        hb_penalty = max(0.0, chk.mean_hb_pct)
        utilities[idx] = chk.delta_m_skel + lambda_xfer * chk.transferred_count - lambda_tc * hb_penalty
        for r in cand.get("rewritten_decls", []):
            if r.get("kernel_pass", False) and r.get("expr_const_present", False):
                dname = r.get("decl_name", "")
                if dname:
                    decl_to_cands.setdefault(dname, []).append(idx)

    # Non-overlapping packing constraints: each declaration covered by at most 1 selected abstraction
    constraint_rows = [cidxs for cidxs in decl_to_cands.values() if len(cidxs) > 1]
    constraints = []
    if constraint_rows:
        a_mat = np.zeros((len(constraint_rows), k_count), dtype=np.float64)
        for row_i, cidxs in enumerate(constraint_rows):
            for ci in cidxs:
                a_mat[row_i, ci] = 1.0
        ub = np.ones(len(constraint_rows), dtype=np.float64)
        constraints.append(LinearConstraint(a_mat, -np.inf, ub))

    integrality = np.ones(k_count, dtype=np.int8)
    bounds = Bounds(lb=np.zeros(k_count), ub=np.ones(k_count))
    res = milp(c=-utilities, integrality=integrality, bounds=bounds, constraints=constraints)

    selected_idxs = (
        [i for i, v in enumerate(res.x) if v > 0.5] if res.success and res.x is not None else []
    )
    selected_ids = [eligible[i][0]["candidate_id"] for i in selected_idxs]
    return {
        "status": "optimal" if res.success else f"solver_status_{res.status}",
        "selected_ids": selected_ids,
        "selected_count": len(selected_ids),
        "total_objective": round(float(sum(utilities[i] for i in selected_idxs)), 4),
        "total_delta_m_skel": round(float(sum(eligible[i][1].delta_m_skel for i in selected_idxs)), 4),
        "total_delta_m_surf": round(float(sum(eligible[i][1].delta_m_surf for i in selected_idxs)), 4),
        "total_transferred": int(sum(eligible[i][1].transferred_count for i in selected_idxs)),
        "rejected": rejected,
    }


def evaluate_phase0_gate(
    no_c15_bp_count: int,
    c0_c4_bp_count: int,
    raw_avg_nodes: float,
    c0_c4_avg_nodes: float,
    rust_ms: float,
    lean_native_ms: float | None,
    sorry_count: int,
    nonstandard_axiom_count: int,
) -> dict[str, Any]:
    """Deterministic Phase-0 GO/NO-GO gate evaluator."""
    if no_c15_bp_count > 0:
        bp_reduction_pct = 100.0 * (no_c15_bp_count - c0_c4_bp_count) / no_c15_bp_count
    else:
        bp_reduction_pct = 100.0 if c0_c4_bp_count == 0 else 0.0
    dag_reduction_pct = (
        100.0 * (raw_avg_nodes - c0_c4_avg_nodes) / raw_avg_nodes if raw_avg_nodes > 0 else 0.0
    )
    checks = {
        "zero_sorry": sorry_count == 0,
        "standard_axioms_only": nonstandard_axiom_count == 0,
        "c15_boilerplate_fp_reduction_ge_80pct": bp_reduction_pct >= 80.0,
    }
    passed = all(checks.values())
    speedup = (
        round(lean_native_ms / max(0.001, rust_ms), 2)
        if lean_native_ms is not None and lean_native_ms > 0
        else None
    )
    return {
        "verdict": "GO_PHASE1" if passed else "HOLD_FIX_PHASE0",
        "checks": checks,
        "boilerplate_fp_reduction_pct": round(bp_reduction_pct, 2),
        "dag_node_reduction_pct": round(dag_reduction_pct, 2),
        "rust_ms": round(rust_ms, 2),
        "lean_native_ms": round(lean_native_ms, 2) if lean_native_ms is not None else None,
        "rust_vs_lean_speedup": speedup,
    }


def evaluate_phase1_gate(
    stitch_missed_total: int,
    stitch_missed_l2: int,
    dts_skel_disc: float,
    b1_skel_disc: float,
    dts_surf_disc: float,
    b1_surf_disc: float,
    ho_in_transfers: int,
    ho_ood_transfers: int,
    dts_skel_ho: float,
    b1_skel_ho: float,
    kernel_soundness_pct: float,
    dedup_leaks: int,
    mean_hb_pct: float,
    max_hb_pct: float,
    wall_minutes: float,
    peak_rss_gib: float,
    top_candidate_reject_rate: float,
) -> dict[str, Any]:
    """Exact locked Phase-1 KILL / PIVOT-A / PIVOT-B / PIVOT-C / ADVANCE gate evaluator (`adversary` #12)."""
    rel_skel = (dts_skel_disc - b1_skel_disc) / max(1e-9, abs(b1_skel_disc)) if b1_skel_disc > 0 else (1.0 if dts_skel_disc > 0 else 0.0)
    rel_surf = (dts_surf_disc - b1_surf_disc) / max(1e-9, abs(b1_surf_disc)) if b1_surf_disc > 0 else (1.0 if dts_surf_disc > 0 else 0.0)
    b1_share = b1_skel_disc / max(1e-9, dts_skel_disc) if dts_skel_disc > 0 else 1.0

    sound = (
        kernel_soundness_pct >= 100.0
        and dedup_leaks == 0
        and mean_hb_pct <= 10.0
        and max_hb_pct <= 25.0
    )

    # Hard KILL checks
    if (
        wall_minutes > 60.0
        or peak_rss_gib > 32.0
        or top_candidate_reject_rate > 0.80
        or (stitch_missed_l2 < 2 and rel_skel < 0.10 and ho_in_transfers == 0)
    ):
        verdict = "HARD_KILL"
    elif (
        sound
        and stitch_missed_total >= 10
        and stitch_missed_l2 >= 5
        and rel_skel >= 0.30
        and rel_surf >= 0.25
        and ho_in_transfers >= max(3, math.ceil(0.30 * stitch_missed_total))
        and dts_skel_ho > b1_skel_ho
        and ho_ood_transfers >= 1
        and wall_minutes <= 30.0
        and peak_rss_gib <= 16.0
    ):
        verdict = "ADVANCE_TIER2"
    elif sound and b1_share >= 0.85:
        verdict = "PIVOT_C_MTW_DOMINATES"
    elif sound and stitch_missed_l2 >= 10 and rel_skel >= 0.30 and rel_surf < 0.25:
        verdict = "PIVOT_B_INFOTREE_LIFTER"
    elif sound and rel_skel > 0.0 and 2 <= stitch_missed_total <= 9:
        verdict = "PIVOT_A_PAPERLIB_84K"
    else:
        verdict = "DIAGNOSE_HOLD"

    return {
        "verdict": verdict,
        "sound": sound,
        "rel_skel_over_b1": round(rel_skel, 4),
        "rel_surf_over_b1": round(rel_surf, 4),
        "b1_share_of_dts": round(b1_share, 4),
    }
