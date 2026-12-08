"""Adversarial Trap (a)/(c) tests: Prop vs Type safety, (C1)/(C1.5)/(C3) & type-index guards.

Verifies:
1. (C1) Decision-procedure certificate sealing on live Phase-0 export.
2. (C1.5) Tactic-boilerplate collapse invariants on live Phase-0 export.
3. (C3) Cost-weighted Prop-irrelevance anti-hallucination (no fake savings on
   unfactored proof-cut payloads).
4. Dependent type-index guard (R1/R2 propositional rewrites banned inside
   dependent type indices).
5. Phase-1 Prop-only scope lock (no `def`/`abbrev`/`instance` body rewriting).
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

from tests.conftest import (
    ARTIFACTS_DIR,
    FORBIDDEN_UNSEALED_CERT_PREFIXES,
    find_unsealed_consts,
    iter_sexp_nodes,
    load_jsonl,
    make_export_record,
    parse_sexp,
    run_rust_engine,
    write_jsonl,
)


def test_c1_certificate_sealing_on_phase0_export(
    phase0_export_rows: list[dict[str, Any]],
) -> None:
    """No unsealed decision-procedure symbols may leak outside `(cert ...)` in (C0)-(C4)."""
    leaks: list[tuple[str, str]] = []
    checked = 0
    for row in phase0_export_rows:
        sexp_str = row.get("proof_c0_c4_sexp")
        if not sexp_str:
            continue
        tree = parse_sexp(sexp_str)
        checked += 1
        for cname in find_unsealed_consts(tree):
            if cname.startswith(FORBIDDEN_UNSEALED_CERT_PREFIXES):
                leaks.append((row["decl_name"], cname))
                if len(leaks) >= 10:
                    break
        for leaf in row.get("cert_leaves", []):
            assert isinstance(leaf.get("id"), str) and leaf["id"], row["decl_name"]
            assert isinstance(leaf.get("tactic_family"), str) and leaf["tactic_family"]
            parse_sexp(leaf["prop_sexp"])
        if len(leaks) >= 10:
            break

    assert checked >= 500, f"Expected >= 500 exported proofs, parsed {checked}"
    assert not leaks, (
        f"(C1) Certificate sealing leak — decision-procedure constants exposed "
        f"outside `(cert ...)`: {leaks}"
    )


def test_c15_boilerplate_collapse_invariants(
    phase0_export_rows: list[dict[str, Any]],
) -> None:
    """(C1.5) must strictly collapse equational elaboration chains and record positive telemetry."""
    total_no_c15 = 0
    total_c0_c4 = 0
    total_collapsed = 0
    eq_chain_decls = 0

    for row in phase0_export_rows:
        n_no = int(row["proof_no_c15_dag_nodes"])
        n_c4 = int(row["proof_c0_c4_dag_nodes"])
        collapsed = int(row["boilerplate_collapsed_nodes"])
        assert collapsed >= 0, (
            f"Negative boilerplate_collapsed_nodes in {row['decl_name']}: {collapsed}"
        )
        assert n_c4 <= n_no + 1, (
            f"(C1.5) inflated DAG in {row['decl_name']}: c0_c4={n_c4} > no_c15={n_no}"
        )
        total_no_c15 += n_no
        total_c0_c4 += n_c4
        total_collapsed += collapsed

        sexp_str = row.get("proof_c0_c4_sexp", "")
        if sexp_str:
            tree = parse_sexp(sexp_str)
            if any(node and node[0] == "eq_chain" for node in iter_sexp_nodes(tree)):
                eq_chain_decls += 1

    assert total_collapsed > 0, (
        "Expected (C1.5) to collapse non-zero equational boilerplate nodes across Std"
    )
    assert total_c0_c4 < total_no_c15, (
        f"(C1.5) did not shrink aggregate DAG nodes: c0_c4={total_c0_c4} vs no_c15={total_no_c15}"
    )
    assert eq_chain_decls > 0, (
        "Expected at least one exported proof to emit a collapsed `(eq_chain ...)` node"
    )


def test_c3_weighted_prop_irrelevance_no_hallucinated_savings(tmp_path: Path) -> None:
    """Weighted `(irrel <P> 500)` leaves must NOT produce fake 500-bit savings when unfactored."""
    # Four theorems across 2 modules share a tiny Subtype.mk wrapper around a
    # distinct heavy 500-bit Prop-irrelevance witness. Even if the outer wrapper
    # is abstracted, the 500-bit cut witness remains at every call site, so
    # delta_m_skel_est MUST stay far below 500 * (support - 1).
    rows = []
    for idx, (mod, val, prop_name) in enumerate(
        [
            ("Synthetic.ModA", "x0", "P0"),
            ("Synthetic.ModA", "x1", "P1"),
            ("Synthetic.ModB", "x2", "P2"),
            ("Synthetic.ModB", "x3", "P3"),
        ]
    ):
        proof = (
            f"(app (app (const Subtype.mk ) (const {val} )) "
            f"(irrel (const {prop_name} ) 500))"
        )
        rows.append(
            make_export_record(
                decl_name=f"{mod}.mk_thm_{idx}",
                module=mod,
                proof_c0_c4_sexp=proof,
                proof_c0_c4_dag_nodes=6,
                proof_no_c15_dag_nodes=6,
                boilerplate_collapsed_nodes=0,
            )
        )

    inp = write_jsonl(tmp_path / "c3_in.jsonl", rows)
    cands, _metrics, _ = run_rust_engine(
        inp,
        "dts_egau",
        tmp_path / "c3_out.jsonl",
        tmp_path / "c3_metrics.json",
        min_support=3,
        min_modules=2,
    )
    for cand in cands:
        est = float(cand["delta_m_skel_est"])
        assert est < 400.0, (
            f"(C3) Anti-hallucination failure: candidate {cand['candidate_id']} claimed "
            f"delta_m_skel_est={est:.1f} bits on a tiny wrapper over unfactored 500-bit "
            f"`(irrel ... 500)` proof-cut leaves (pattern={cand['pattern_sexp']})"
        )


def test_dependent_type_index_propositional_rewrite_guard(tmp_path: Path) -> None:
    """Propositional AC/commutativity rules (R1/R2) must NOT fire inside dependent type indices."""
    # Two pairs of theorems carry `Fin (a + b)` vs `Fin (b + a)` inside the
    # TYPE of a dependent `forall` binder (a type-index slot), with distinct
    # uninterpreted bodies so the ONLY way to merge across ModA and ModB is an
    # illegal propositional commutativity rewrite inside the binder's type index.
    rows = [
        make_export_record(
            decl_name="Synthetic.DepA.t1",
            module="Synthetic.DepA",
            proof_c0_c4_sexp=(
                "(forall s0 (app (const Fin ) "
                "(app (app (const Nat.add ) (const a1 )) (const b1 ))) "
                "(app (const useA ) (slot s0)))"
            ),
        ),
        make_export_record(
            decl_name="Synthetic.DepA.t2",
            module="Synthetic.DepA",
            proof_c0_c4_sexp=(
                "(forall s0 (app (const Fin ) "
                "(app (app (const Nat.add ) (const a2 )) (const b2 ))) "
                "(app (const useA ) (slot s0)))"
            ),
        ),
        make_export_record(
            decl_name="Synthetic.DepB.t3",
            module="Synthetic.DepB",
            proof_c0_c4_sexp=(
                "(forall s0 (app (const Fin ) "
                "(app (app (const Nat.add ) (const b3 )) (const a3 ))) "
                "(app (const useB ) (slot s0)))"
            ),
        ),
        make_export_record(
            decl_name="Synthetic.DepB.t4",
            module="Synthetic.DepB",
            proof_c0_c4_sexp=(
                "(forall s0 (app (const Fin ) "
                "(app (app (const Nat.add ) (const b4 )) (const a4 ))) "
                "(app (const useB ) (slot s0)))"
            ),
        ),
    ]
    inp = write_jsonl(tmp_path / "dep_in.jsonl", rows)
    cands, _metrics, _ = run_rust_engine(
        inp,
        "dts_egau",
        tmp_path / "dep_out.jsonl",
        tmp_path / "dep_metrics.json",
        min_support=3,
        min_modules=2,
    )
    # Any candidate matching inside a `forall` binder type MUST NOT rewrite a
    # type-index `Nat.add` into an `ac_bag` or apply `dual`/`op` transport inside
    # the type position of a binder.
    for cand in cands:
        tree = parse_sexp(cand["pattern_sexp"])
        for node in iter_sexp_nodes(tree):
            if node and node[0] in ("forall", "lam") and len(node) >= 3:
                binder_type = node[2]
                for sub in iter_sexp_nodes(binder_type):
                    assert not (sub and sub[0] in ("ac_bag", "dual", "op")), (
                        f"Dependent type-index guard violated: propositional node `{sub[0]}` "
                        f"appeared inside `{node[0]}` binder type in {cand['pattern_sexp']}"
                    )


def test_tier1_prop_only_scope_lock(tmp_path: Path) -> None:
    """Tier-1 engine & verifier must NEVER rewrite non-Prop (`def`/`abbrev`/`instance`) bodies."""
    # 1. Synthetic test against mathabstract-engine: 4 identical `def` bodies (is_prop=False)
    rows = []
    for idx, mod in enumerate(["ModA", "ModA", "ModB", "ModB"]):
        rows.append(
            make_export_record(
                decl_name=f"{mod}.comp_def_{idx}",
                module=mod,
                kind="def",
                is_prop=False,
                proof_c0_c4_sexp=(
                    "(app (app (const Nat.add ) "
                    "(app (app (const Nat.mul ) (const k )) (const k ))) (lit 1))"
                ),
                stmt_norm_sexp="(const Nat )",
            )
        )
    inp = write_jsonl(tmp_path / "nonprop_in.jsonl", rows)
    cands, _metrics, _ = run_rust_engine(
        inp,
        "dts_egau",
        tmp_path / "nonprop_out.jsonl",
        tmp_path / "nonprop_metrics.json",
        min_support=3,
        min_modules=2,
    )
    assert cands == [], (
        f"Tier-1 Prop-only scope lock violated: engine emitted {len(cands)} candidate(s) "
        f"from `is_prop=false` computational `def` bodies!"
    )

    # 2. Live Phase-0 artifact cross-check: no admissible verified candidate rewrites a non-Prop decl
    export_path = ARTIFACTS_DIR / "phase0_export.jsonl"
    if export_path.is_file():
        prop_map = {
            r["decl_name"]: bool(r["is_prop"]) for r in load_jsonl(export_path)
        }
        for ver_path in sorted(ARTIFACTS_DIR.glob("phase0_verified_*.jsonl")):
            for vrow in load_jsonl(ver_path):
                if not vrow.get("admissible"):
                    continue
                for rw in vrow.get("rewritten_decls", []):
                    dname = rw["decl_name"]
                    assert prop_map.get(dname, True) is True, (
                        f"Admissible Tier-1 candidate {vrow['candidate_id']} in {ver_path.name} "
                        f"rewrote non-Prop declaration `{dname}`!"
                    )
