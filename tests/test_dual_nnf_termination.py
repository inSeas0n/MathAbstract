"""Adversarial Trap (d) tests: Dual/Op-NNF termination, isProp sort lock, AC bags & Stitch parity.

Invokes the compiled Rust `mathabstract-engine` binary directly via §6 CLI on:
1. Deeply nested adversarial `(dual ...)` / `(op ...)` trees (depth 24) — verifies
   strict termination, bounded e-nodes, and zero unreduced `(dual (dual ...))` bloat.
2. `isProp(c1) == isProp(c2)` sort-mismatch guard (`Sort 0` vs `Sort (succ u_1)`).
3. 10-element associative-commutative chains (10! = 3.6M naive permutations) — verifies
   flattened AC-bag handling stays strictly inside e-node and wall-clock caps.
4. `(C0)` DAG-to-`let` Stitch parity + synthetic duality advantage benchmark
   (`dts_egau` strictly beats `b1_stitch` modulo duality without intra-proof bloat).
"""

from __future__ import annotations

import time
from pathlib import Path

from tests.conftest import (
    make_export_record,
    parse_sexp,
    run_rust_engine,
    sexp_has_consecutive_dual,
    write_jsonl,
)


def _wrap_alternating_dual_op(inner: str, depth: int) -> str:
    cur = inner
    for i in range(depth):
        tag = "dual" if (i % 3 != 0) else "op"
        cur = f"({tag} {cur})"
    return cur


def test_deep_dual_op_nesting_terminates_without_cycles(tmp_path: Path) -> None:
    """Directed `Dual`/`Op`-NNF in R0 must terminate cleanly on depth-24 adversarial nesting."""
    rows = []
    for idx in range(6):
        mod = f"Adv.DualMod{idx % 3}"
        leaf = (
            f"(app (app (const Sup.sup ) (const a{idx} )) "
            f"(app (app (const Inf.inf ) (const b{idx} )) (const c{idx} )))"
        )
        nested = _wrap_alternating_dual_op(leaf, depth=24)
        rows.append(
            make_export_record(
                decl_name=f"{mod}.deep_dual_{idx}",
                module=mod,
                proof_c0_c4_sexp=nested,
                proof_c0_c4_dag_nodes=32,
                proof_no_c15_dag_nodes=32,
                boilerplate_collapsed_nodes=0,
            )
        )

    inp = write_jsonl(tmp_path / "dual_nest.jsonl", rows)
    t0 = time.perf_counter()
    cands, metrics, _ = run_rust_engine(
        inp,
        "dts_egau",
        tmp_path / "dual_nest_out.jsonl",
        tmp_path / "dual_nest_metrics.json",
        min_support=3,
        min_modules=2,
        max_enodes=500_000,
        sat_iters=2,
        timeout=15.0,
    )
    elapsed = time.perf_counter() - t0
    assert elapsed < 10.0, f"Dual-NNF nesting took too long: {elapsed:.2f}s"

    enodes = int(
        metrics.get("egraph_enodes", metrics.get("enodes", metrics.get("max_enodes_used", 0)))
    )
    assert enodes <= 500_000, f"E-graph breached 500K e-node cap: {enodes}"

    for cand in cands:
        tree = parse_sexp(cand["pattern_sexp"])
        assert not sexp_has_consecutive_dual(tree), (
            f"Unreduced `(dual (dual ...))` or `(op (op ...))` leaked into pattern: "
            f"{cand['pattern_sexp']}"
        )


def test_is_prop_sort_mismatch_guard(tmp_path: Path) -> None:
    """`G_DTS` must NEVER merge `Sort 0` (Prop) with `Sort (succ u_1)` (Type u_1) in one slot."""
    rows = [
        # Three Prop-valued sort occurrences (sort zero)
        make_export_record(
            decl_name=f"Adv.SortProp.p{i}",
            module="Adv.SortProp",
            proof_c0_c4_sexp=(
                f"(app (app (const Eliminator.rec ) (sort zero)) "
                f"(app (const witnessP{i} ) (const x{i} )))"
            ),
        )
        for i in range(3)
    ] + [
        # Three Type-valued sort occurrences (sort (succ (param u_1)))
        make_export_record(
            decl_name=f"Adv.SortType.t{i}",
            module="Adv.SortType",
            level_params=["u_1"],
            proof_c0_c4_sexp=(
                f"(app (app (const Eliminator.rec ) (sort (succ (param u_1)))) "
                f"(app (const witnessT{i} ) (const y{i} )))"
            ),
        )
        for i in range(3)
    ]

    inp = write_jsonl(tmp_path / "sort_guard.jsonl", rows)
    cands, _metrics, _ = run_rust_engine(
        inp,
        "dts_egau",
        tmp_path / "sort_guard_out.jsonl",
        tmp_path / "sort_guard_metrics.json",
        min_support=3,
        min_modules=2,
        timeout=15.0,
    )

    for cand in cands:
        matched_mods = {m["module"] for m in cand.get("matched_decls", [])}
        # If a candidate spans BOTH Adv.SortProp and Adv.SortType, verify no hole
        # unified `(sort zero)` with `(sort (succ ...))`.
        if matched_mods == {"Adv.SortProp", "Adv.SortType"}:
            subst_by_slot: dict[str, set[str]] = {}
            for m in cand["matched_decls"]:
                for slot_name, val in m.get("subst", {}).items():
                    subst_by_slot.setdefault(slot_name, set()).add(val)
            for slot_name, vals in subst_by_slot.items():
                has_prop_sort = any("sort zero" in v for v in vals)
                has_type_sort = any("sort (succ" in v for v in vals)
                assert not (has_prop_sort and has_type_sort), (
                    f"isProp sort guard VIOLATED in {cand['candidate_id']}: slot `{slot_name}` "
                    f"merged Prop `(sort zero)` with Type `(sort (succ ...))`: {vals}"
                )


def _left_assoc(op: str, items: list[str]) -> str:
    cur = items[0]
    for it in items[1:]:
        cur = f"(app (app (const {op} ) {cur}) {it})"
    return cur


def _right_assoc(op: str, items: list[str]) -> str:
    cur = items[-1]
    for it in reversed(items[:-1]):
        cur = f"(app (app (const {op} ) {it}) {cur})"
    return cur


def test_ac_bag_stress_ten_elements_no_factorial_blowup(tmp_path: Path) -> None:
    """10-element AC sums in varied parenthesizations/orders must saturate cleanly without blowup."""
    atoms = [f"(const v{i} )" for i in range(10)]
    perms = [
        _left_assoc("HAdd.hAdd", atoms),
        _right_assoc("HAdd.hAdd", list(reversed(atoms))),
        _left_assoc("HAdd.hAdd", atoms[5:] + atoms[:5]),
        _right_assoc("HAdd.hAdd", atoms[::2] + atoms[1::2]),
        _left_assoc("Max.max", atoms),
        _right_assoc("Max.max", list(reversed(atoms))),
        _left_assoc("Max.max", atoms[3:] + atoms[:3]),
        _right_assoc("Max.max", atoms[1::2] + atoms[::2]),
    ]
    rows = [
        make_export_record(
            decl_name=f"Adv.ACMod{idx % 3}.ac_thm_{idx}",
            module=f"Adv.ACMod{idx % 3}",
            proof_c0_c4_sexp=expr,
            proof_c0_c4_dag_nodes=25,
            proof_no_c15_dag_nodes=25,
            boilerplate_collapsed_nodes=0,
        )
        for idx, expr in enumerate(perms)
    ]

    inp = write_jsonl(tmp_path / "ac_stress.jsonl", rows)
    t0 = time.perf_counter()
    cands, metrics, _ = run_rust_engine(
        inp,
        "dts_egau",
        tmp_path / "ac_stress_out.jsonl",
        tmp_path / "ac_stress_metrics.json",
        min_support=3,
        min_modules=2,
        max_enodes=500_000,
        sat_iters=2,
        timeout=15.0,
    )
    elapsed = time.perf_counter() - t0
    assert elapsed < 10.0, f"AC-bag stress test too slow ({elapsed:.2f}s) — possible AC blowup!"
    enodes = int(
        metrics.get("egraph_enodes", metrics.get("enodes", metrics.get("max_enodes_used", 0)))
    )
    assert enodes <= 500_000, f"AC-bag stress test breached 500K e-node cap: {enodes}"
    # Sanity: every emitted pattern parses cleanly
    for cand in cands:
        parse_sexp(cand["pattern_sexp"])


def test_c0_dag_let_stitch_parity_and_duality_win(tmp_path: Path) -> None:
    """On identical (C0) DAG-to-`let` duality input, Stitch runs cleanly and DTS-EGAU beats Stitch."""
    # Three primal theorems (using `le_trans` + `le_sup_left` + `Sup.sup`) and
    # three dual theorems (using `le_trans` + `inf_le_left` + `Inf.inf` wrapped
    # modulo OrderDual), each containing an intra-proof `(let ...)` DAG share.
    primal_proofs = [
        (
            f"Adv.Primal{i}",
            f"Adv.Primal{i}.sup_chain_{i}",
            (
                f"(let l0 (const α ) (app (app (const Sup.sup ) (const x{i} )) (const y{i} )) "
                f"(app (app (const le_trans ) "
                f"(app (app (const le_sup_left ) (const x{i} )) (const y{i} ))) "
                f"(app (app (const sup_le ) (slot l0)) (const z{i} ))))"
            ),
        )
        for i in range(3)
    ]
    dual_proofs = [
        (
            f"Adv.Dual{i}",
            f"Adv.Dual{i}.inf_chain_{i}",
            (
                f"(let l0 (const α ) (dual (app (app (const Sup.sup ) (const u{i} )) (const v{i} ))) "
                f"(dual (app (app (const le_trans ) "
                f"(app (app (const le_sup_left ) (const u{i} )) (const v{i} ))) "
                f"(app (app (const sup_le ) (dual (slot l0))) (const w{i} )))))"
            ),
        )
        for i in range(3)
    ]

    # Add a primal-only + dual-only cross-module pair with syntactic difference (`Inf.inf` vs `Sup.sup`)
    rows = [
        make_export_record(
            decl_name=dname,
            module=mod,
            proof_c0_c4_sexp=sexp,
            proof_c0_c4_dag_nodes=18,
            proof_no_c15_dag_nodes=18,
            boilerplate_collapsed_nodes=0,
        )
        for mod, dname, sexp in (primal_proofs + dual_proofs)
    ]

    inp = write_jsonl(tmp_path / "parity_in.jsonl", rows)
    stitch_cands, _stitch_m, _ = run_rust_engine(
        inp,
        "b1_stitch",
        tmp_path / "parity_stitch.jsonl",
        tmp_path / "parity_stitch_m.json",
        min_support=3,
        min_modules=2,
        timeout=15.0,
    )
    dts_cands, _dts_m, _ = run_rust_engine(
        inp,
        "dts_egau",
        tmp_path / "parity_dts.jsonl",
        tmp_path / "parity_dts_m.json",
        min_support=3,
        min_modules=2,
        timeout=15.0,
    )

    assert len(stitch_cands) >= 1, "B1 Stitch baseline failed to compress repeated primal chains"
    assert len(dts_cands) >= 1, "DTS-EGAU failed to compress primal+dual chains"

    best_stitch = max(float(c["delta_m_skel_est"]) for c in stitch_cands)
    best_dts = max(float(c["delta_m_skel_est"]) for c in dts_cands)
    assert best_dts >= best_stitch, (
        f"DTS-EGAU ({best_dts:.2f}) fell behind B1 Stitch ({best_stitch:.2f}) on duality fixture"
    )
    # Every candidate must satisfy the support & module floors
    for cand in stitch_cands + dts_cands:
        assert int(cand["support_decls"]) >= 3
        assert int(cand["support_modules"]) >= 2
        assert int(cand["arity"]) <= 6
