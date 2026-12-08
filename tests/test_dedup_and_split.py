"""Adversarial Trap (e)/(f) & G3 tests: Sealed Topological Split, FCA Basis, and D0-D3 Dedup.

Verifies:
1. `manifests/phase1_split.json`: schema parity, SHA-256 integrity, disjoint splits,
   AND independent zero-leak verification directly against read-only `mathlib_dag.sqlite`.
2. `manifests/subobject_14_families.json`: non-empty deduplicated 14-family subobject manifest.
3. Exact FCA Duquenne-Guigues canonical implication basis recovery on a synthetic
   inverted-dependency 14-family subobject context via `mathabstract.fca_synth`.
4. `D0`-`D3` deduplication + zero-sorry/axiom edge cases via live Lean `verifier`.
"""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path

from tests.conftest import (
    MANIFESTS_DIR,
    MATHLIB_DAG_SQLITE,
    make_export_record,
    run_lean_verifier,
    write_jsonl,
)


def test_phase1_sealed_topological_split_integrity_and_db_zero_leak() -> None:
    """Independently re-verify `manifests/phase1_split.json` has 0 reverse imports in SQLite."""
    manifest_path = MANIFESTS_DIR / "phase1_split.json"
    assert manifest_path.is_file(), f"Missing sealed split manifest: {manifest_path}"
    data = json.loads(manifest_path.read_text(encoding="utf-8"))

    # §3 required keys
    for key in (
        "phase",
        "target_root",
        "mathlib_tag",
        "sha256_manifest",
        "disc_to_ho_leak",
        "depth_cutoff",
        "discovery_modules",
        "holdout_in_modules",
        "holdout_ood_modules",
        "stats",
    ):
        assert key in data, f"Manifest missing locked §3 key `{key}`"

    sha = str(data["sha256_manifest"])
    assert len(sha) == 64 and all(c in "0123456789abcdef" for c in sha.lower()), (
        f"Invalid sha256_manifest: {sha!r}"
    )
    assert int(data["disc_to_ho_leak"]) == 0, (
        f"Manifest reports non-zero disc_to_ho_leak={data['disc_to_ho_leak']}"
    )

    disc = set(data["discovery_modules"])
    ho_in = set(data["holdout_in_modules"])
    ho_ood = set(data["holdout_ood_modules"])
    assert len(disc) >= 10, f"Discovery split too small: {len(disc)} modules"
    assert len(ho_in) >= 3, f"Holdout-in split too small: {len(ho_in)} modules"
    assert len(ho_ood) >= 5, f"Holdout-OOD split too small: {len(ho_ood)} modules"
    assert disc.isdisjoint(ho_in), f"Discovery/Holdout-in overlap: {disc & ho_in}"
    assert disc.isdisjoint(ho_ood), f"Discovery/Holdout-OOD overlap: {disc & ho_ood}"
    assert ho_in.isdisjoint(ho_ood), f"Holdout-in/Holdout-OOD overlap: {ho_in & ho_ood}"

    stats = data["stats"]
    assert int(stats["disc_mods"]) == len(disc)
    assert int(stats["ho_in_mods"]) == len(ho_in)
    assert int(stats["disc_thms"]) > 0
    assert int(stats["ho_in_thms"]) > 0

    # Independent SQLite ground-truth verification (cannot be spoofed by JSON!)
    if MATHLIB_DAG_SQLITE.is_file():
        uri = f"file:{MATHLIB_DAG_SQLITE.as_posix()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            cur = con.cursor()
            mod_rows = cur.execute(
                "SELECT module_id, module_name FROM module_nodes"
            ).fetchall()
            name_to_id = {name: mid for mid, name in mod_rows}
            disc_ids = {name_to_id[m] for m in disc if m in name_to_id}
            ho_in_ids = {name_to_id[m] for m in ho_in if m in name_to_id}
            assert len(disc_ids) == len(disc), "Unknown discovery modules not in mathlib_dag.sqlite"
            assert len(ho_in_ids) == len(ho_in), "Unknown holdout_in modules not in mathlib_dag.sqlite"

            # Direct AND transitive reverse-import check: no module in `disc` may
            # import any module in `ho_in` (directly or transitively within the slice).
            all_edges = cur.execute("SELECT src, dst FROM module_imports").fetchall()
            adj: dict[int, list[int]] = {}
            for src, dst in all_edges:
                adj.setdefault(src, []).append(dst)

            direct_leaks = [
                (src, dst)
                for src in disc_ids
                for dst in adj.get(src, ())
                if dst in ho_in_ids
            ]
            assert not direct_leaks, (
                f"CRITICAL G3 LEAK: {len(direct_leaks)} direct import edge(s) from "
                f"discovery_modules -> holdout_in_modules!"
            )

            # Transitive BFS from disc_ids over full import graph must never reach ho_in_ids
            seen = set(disc_ids)
            queue = list(disc_ids)
            while queue:
                cur_id = queue.pop()
                for nxt in adj.get(cur_id, ()):
                    assert nxt not in ho_in_ids, (
                        f"CRITICAL G3 TRANSITIVE LEAK: discovery module transitively imports "
                        f"holdout_in module id={nxt}!"
                    )
                    if nxt not in seen:
                        seen.add(nxt)
                        queue.append(nxt)
        finally:
            con.close()


def test_subobject_14_families_manifest_present_and_clean() -> None:
    """`manifests/subobject_14_families.json` must list clean, deduplicated subobject families."""
    path = MANIFESTS_DIR / "subobject_14_families.json"
    assert path.is_file(), f"Missing Phase-2 subobject family manifest: {path}"
    data = json.loads(path.read_text(encoding="utf-8"))
    families = data.get("families", data if isinstance(data, list) else [])
    assert isinstance(families, list) and len(families) >= 12, (
        f"Expected >= 12 curated subobject families (14 target), got {len(families)}"
    )
    names = [
        f["name"] if isinstance(f, dict) and "name" in f else str(f) for f in families
    ]
    assert len(names) == len(set(names)), f"Duplicate family entries found: {names}"


def _build_synthetic_14_family_context() -> dict[str, set[str]]:
    """Synthetic 14-family subobject context with known exact Duquenne-Guigues basis.

    Ground-truth implications:
    - {complete_lattice} -> {has_bot, has_top, has_sInf, has_inf, has_sup}
    - {has_sInf} -> {complete_lattice, has_bot, has_top, has_inf, has_sup}
    - {galois_closure} -> {has_sInf, complete_lattice, has_bot, has_top, has_inf, has_sup}
    - {has_carrier} is universal ({} -> {has_carrier})
    - {has_inf, has_sup, has_bot, has_top} is NOT sufficient for {has_sInf} (FinSublattice counterexample!)
    """
    full = {
        "has_carrier",
        "has_bot",
        "has_top",
        "has_inf",
        "has_sup",
        "has_sInf",
        "complete_lattice",
        "galois_closure",
    }
    complete_no_galois = full - {"galois_closure"}
    bounded_only = {"has_carrier", "has_bot", "has_top", "has_inf", "has_sup"}
    carrier_only = {"has_carrier", "has_inf"}

    return {
        "Subgroup": set(full),
        "Submonoid": set(full),
        "Subsemigroup": set(complete_no_galois),
        "Subring": set(full),
        "Subsemiring": set(full),
        "Submodule": set(full),
        "Subalgebra": set(full),
        "IntermediateField": set(full),
        "Subfield": set(full),
        "LieSubmodule": set(complete_no_galois),
        "Ideal": set(full),
        "Substructure": set(full),
        "BoundedSublattice": set(bounded_only),
        "MeetSubsemilattice": set(carrier_only),
    }


def _implication_holds(
    ctx: dict[str, set[str]], premise: frozenset[str], conclusion: frozenset[str]
) -> bool:
    return all(conclusion <= attrs for attrs in ctx.values() if premise <= attrs)


def _closure_under_rules(
    seed: set[str], rules: list[tuple[frozenset[str], frozenset[str]]]
) -> frozenset[str]:
    cur = set(seed)
    changed = True
    while changed:
        changed = False
        for prem, conc in rules:
            if prem <= cur and not (conc <= cur):
                cur |= conc
                changed = True
    return frozenset(cur)


def test_fca_duquenne_guigues_basis_recovery_on_14_family_context() -> None:
    """`mathabstract.fca_synth` must recover the exact sound, complete, irredundant DG basis."""
    from mathabstract.fca_synth import FormalContext

    ctx = _build_synthetic_14_family_context()
    objects = sorted(ctx.keys())
    attrs = sorted({a for s in ctx.values() for a in s})
    fc = FormalContext(objects=objects, attributes=attrs, incidence=ctx)
    raw_basis = fc.duquenne_guigues_basis()

    # Normalize output Implication dataclass items to (frozenset(prem), frozenset(conc))
    rules: list[tuple[frozenset[str], frozenset[str]]] = []
    for item in raw_basis:
        pf = frozenset(item.premise)
        cf = frozenset(item.conclusion)
        assert cf - pf, f"Trivial empty-gain implication emitted: {pf} -> {cf}"
        rules.append((pf, cf))

    assert len(rules) >= 3, f"Expected >= 3 canonical DG implications, got {rules}"

    # 1. Soundness: every emitted implication MUST hold in the 14-family context
    for prem, conc in rules:
        assert _implication_holds(ctx, prem, conc), (
            f"Unsound FCA implication {set(prem)} -> {set(conc)} violated by context!"
        )

    # 2. Completeness: key ground-truth closures must be entailed
    assert "has_carrier" in _closure_under_rules(set(), rules)
    assert "complete_lattice" in _closure_under_rules({"has_sInf"}, rules)
    assert "has_sInf" in _closure_under_rules({"complete_lattice"}, rules)
    assert "has_sInf" in _closure_under_rules({"galois_closure"}, rules)
    # Non-entailment sharpness check: bounded_only must NOT imply has_sInf!
    assert "has_sInf" not in _closure_under_rules(
        {"has_carrier", "has_bot", "has_top", "has_inf", "has_sup"}, rules
    ), "FCA basis falsely implied `has_sInf` from bounded lattice without completeness!"

    # 3. Irredundancy (minimality of Duquenne-Guigues stem basis): removing any rule
    #    must fail to derive that rule's conclusion from its premise.
    for idx, (prem, conc) in enumerate(rules):
        others = rules[:idx] + rules[idx + 1 :]
        derived = _closure_under_rules(set(prem), others)
        assert not (conc <= derived), (
            f"Redundant implication in DG basis at index {idx}: {set(prem)} -> {set(conc)} "
            f"already entailed by remaining rules!"
        )


def test_verifier_d0_d3_dedup_and_sorry_axiom_rejection(tmp_path: Path) -> None:
    """Live Lean `verifier` must reject D0 dual-orbit pairs, D1 existing lemmas, and sorryAx."""
    # Use real `Init.Data.*` modules so `verifier` loads the live Lean 4.36.0 environment.
    class_dag = {
        "classes": {
            "LE": {"parents": [], "projections": {}},
        },
        "to_dual_twins": {
            "Std.le_trans": "Std.lt_trans",
        },
        "to_additive_twins": {},
    }
    class_dag_path = tmp_path / "dedup_class_dag.json"
    class_dag_path.write_text(json.dumps(class_dag, indent=2), encoding="utf-8")

    export_rows = [
        make_export_record(
            decl_name="Std.le_trans",
            module="Init.Data.Order.Lemmas",
            is_to_dual_or_additive_twin=True,
            twin_source="Std.lt_trans",
            proof_c0_c4_sexp="(app (app (const Std.le_trans ) (slot s0)) (slot s1))",
        ),
        make_export_record(
            decl_name="Std.lt_trans",
            module="Init.Data.Order.Lemmas",
            is_to_dual_or_additive_twin=True,
            twin_source="Std.le_trans",
            proof_c0_c4_sexp="(dual (app (app (const Std.le_trans ) (slot s0)) (slot s1)))",
        ),
        make_export_record(
            decl_name="List.append_assoc",
            module="Init.Data.List.Lemmas",
            stmt_norm_sexp=(
                "(forall s0 (sort (succ (param u_1))) "
                "(forall s1 (app (const List ) (slot s0)) "
                "(forall s2 (app (const List ) (slot s0)) "
                "(forall s3 (app (const List ) (slot s0)) "
                "(app (app (app (const Eq ) (app (const List ) (slot s0))) "
                "(app (app (const HAppend.hAppend ) (app (app (const HAppend.hAppend ) (slot s1)) (slot s2))) (slot s3))) "
                "(app (app (const HAppend.hAppend ) (slot s1)) (app (app (const HAppend.hAppend ) (slot s2)) (slot s3))))))))"
            ),
            proof_c0_c4_sexp="(app (app (const List.append_assoc ) (slot s1)) (slot s2))",
        ),
    ]
    export_path = write_jsonl(tmp_path / "dedup_export.jsonl", export_rows)

    cand_rows = [
        # Case 1 (D0): All matched decls are already a `to_dual` twin orbit!
        {
            "candidate_id": "adv_d0_dual_orbit",
            "method": "dts_egau",
            "track": "proof_core",
            "pattern_sexp": "(app (app (const Std.le_trans ) (hole h0)) (hole h1))",
            "type_sexp": None,
            "arity": 2,
            "slots": [
                {"slot": "h0", "type_sexp": None, "is_prop": False, "order": 0},
                {"slot": "h1", "type_sexp": None, "is_prop": False, "order": 0},
            ],
            "required_classes": [],
            "matched_decls": [
                {
                    "decl_name": "Std.le_trans",
                    "module": "Init.Data.Order.Lemmas",
                    "subst": {"h0": "(slot s0)", "h1": "(slot s1)"},
                    "transport_wrapper": "none",
                    "witness_bits": 0.0,
                    "saved_bits_est": 20.0,
                },
                {
                    "decl_name": "Std.lt_trans",
                    "module": "Init.Data.Order.Lemmas",
                    "subst": {"h0": "(slot s0)", "h1": "(slot s1)"},
                    "transport_wrapper": "dual",
                    "witness_bits": 2.0,
                    "saved_bits_est": 20.0,
                },
            ],
            "pattern_bits": 8.0,
            "delta_m_skel_est": 30.0,
            "support_decls": 2,
            "support_modules": 1,
            "is_boilerplate_pattern": False,
        },
        # Case 2 (Sorry injection): Proof pattern directly calls `sorryAx`!
        {
            "candidate_id": "adv_sorry_inject",
            "method": "dts_egau",
            "track": "proof_core",
            "pattern_sexp": "(app (app (const sorryAx ) (hole h0)) (const Bool.false ))",
            "type_sexp": "(forall h0 (sort zero) (slot h0))",
            "arity": 1,
            "slots": [{"slot": "h0", "type_sexp": "(sort zero)", "is_prop": True, "order": 0}],
            "required_classes": [],
            "matched_decls": [
                {
                    "decl_name": "Std.le_trans",
                    "module": "Init.Data.Order.Lemmas",
                    "subst": {"h0": "(const True )"},
                    "transport_wrapper": "none",
                    "witness_bits": 0.0,
                    "saved_bits_est": 30.0,
                }
            ],
            "pattern_bits": 5.0,
            "delta_m_skel_est": 25.0,
            "support_decls": 3,
            "support_modules": 2,
            "is_boilerplate_pattern": False,
        },
        # Case 3 (D1 existing Std lemma duplicate): Verbatim duplicate of `List.append_assoc`
        {
            "candidate_id": "adv_d1_existing_list_append_assoc",
            "method": "dts_egau",
            "track": "proof_core",
            "pattern_sexp": "(app (app (const List.append_assoc ) (hole h0)) (hole h1))",
            "type_sexp": export_rows[2]["stmt_norm_sexp"],
            "arity": 2,
            "slots": [
                {"slot": "h0", "type_sexp": None, "is_prop": False, "order": 0},
                {"slot": "h1", "type_sexp": None, "is_prop": False, "order": 0},
            ],
            "required_classes": [],
            "matched_decls": [
                {
                    "decl_name": "List.append_assoc",
                    "module": "Init.Data.List.Lemmas",
                    "subst": {"h0": "(slot s1)", "h1": "(slot s2)"},
                    "transport_wrapper": "none",
                    "witness_bits": 0.0,
                    "saved_bits_est": 20.0,
                }
            ],
            "pattern_bits": 10.0,
            "delta_m_skel_est": 20.0,
            "support_decls": 3,
            "support_modules": 2,
            "is_boilerplate_pattern": False,
        },
    ]
    cands_path = write_jsonl(tmp_path / "dedup_cands.jsonl", cand_rows)
    out_path = tmp_path / "dedup_verified.jsonl"

    verified, _ = run_lean_verifier(
        cands_path, export_path, class_dag_path, out_path, check_dedup=True
    )
    by_id = {v["candidate_id"]: v for v in verified}
    assert set(by_id) == {
        "adv_d0_dual_orbit",
        "adv_sorry_inject",
        "adv_d1_existing_list_append_assoc",
    }

    # D0 dual-orbit MUST NOT be admitted as Brand-New-Lemma
    v_d0 = by_id["adv_d0_dual_orbit"]
    assert v_d0["admissible"] is False, f"D0 dual-orbit was falsely admitted: {v_d0}"
    assert v_d0["dedup_stage"] != "Brand-New-Lemma" or v_d0.get("reject_reason"), (
        f"D0 dual-orbit must be flagged as non-novel: {v_d0}"
    )

    # Sorry injection MUST be rejected with sorry_free=False (or kernel_pass=False)
    v_sorry = by_id["adv_sorry_inject"]
    assert v_sorry["admissible"] is False, f"sorryAx candidate was falsely admitted: {v_sorry}"
    assert v_sorry["sorry_free"] is False or v_sorry["kernel_pass"] is False, (
        f"sorryAx candidate must fail sorry_free or kernel_pass: {v_sorry}"
    )

    # Existing Std lemma duplicate MUST NOT be admitted as Brand-New-Lemma
    v_d1 = by_id["adv_d1_existing_list_append_assoc"]
    assert v_d1["admissible"] is False, (
        f"D1 existing Std lemma duplicate was falsely admitted: {v_d1}"
    )
    assert v_d1["dedup_stage"] != "Brand-New-Lemma", (
        f"D1 duplicate of List.append_assoc falsely tagged Brand-New-Lemma: {v_d1}"
    )
