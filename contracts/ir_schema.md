# MathAbstract Locked Cross-Component IR Contract (v1.0)

This file is the single source of truth shared across `lean_env/` (`infra-scout`), `rust_engine/` + `python/mathabstract/` (`math-architect`), and `tests/` (`adversary`). Do not alter field names without coordinator approval.

## 1. Repository Ownership Partition (Strict Disjoint Paths)
- `lean_env/**` — owned by `infra-scout` (`lean_env/std_scout/` zero-dep Phase 0 + `lean_env/mathlib_scout/` Phase 1/2).
- `rust_engine/**`, `python/**`, `pyproject.toml`, `manifests/**` — owned by `math-architect`.
- `tests/**`, `reports/**` — owned by `adversary` (verifier).
- `contracts/**` — coordinator-owned.

## 2. Canonical S-Expression Grammar (`*_sexp`)
Every exported term/statement/proof-core uses unambiguous prefix S-expressions:
- Binders: `(lam <slot> <type_sexp> <body_sexp>)`, `(forall <slot> <type_sexp> <body_sexp>)`, `(let <slot> <type_sexp> <val_sexp> <body_sexp>)`
- Application: curried binary `(app <fn_sexp> <arg_sexp>)`
- Atoms: `(const <Full.Name> <lvl_csv_or_empty>)`, `(slot <sK>)`, `(bvar <idx>)`, `(lit <val>)`, `(sort <lvl_sexp>)`
- Shared-identity typeclass placeholder `(C2)`: `(inst <ClassHead> <shared_id>)`
- Sealed decision-procedure certificate `(C1)`: `(cert <tactic_family> <prop_sexp>)`
- Boilerplate-collapsed equational chain `(C1.5)`: `(eq_chain <step_sexp> ...)`
- Cost-weighted Prop-irrelevance placeholder `(C3)`: `(irrel <prop_sexp> <cut_bits_int>)`
- Functor-stratified duality wrappers (`R0`): `(dual <expr_sexp>)`, `(op <expr_sexp>)`
- Flattened AC bags (`R2`): `(ac_bag <op_name> <elem_sexp> ...)`

## 3. Split Manifest Schema (`manifests/<phase>_split.json`)
```json
{
  "phase": "phase1",
  "target_root": "Mathlib.Order.Heyting.Hom",
  "mathlib_tag": "v4.36.0",
  "sha256_manifest": "<64-hex>",
  "disc_to_ho_leak": 0,
  "depth_cutoff": 9,
  "discovery_modules": ["..."],
  "holdout_in_modules": ["..."],
  "holdout_ood_modules": ["..."],
  "stats": {"disc_mods": 0, "ho_in_mods": 0, "disc_thms": 0, "ho_in_thms": 0}
}
```

## 4. Lean Exporter Output Schema (`artifacts/<phase>_export.jsonl`)
One UTF-8 JSON object per line per exported declaration:
```json
{
  "decl_name": "List.append_assoc",
  "module": "Init.Data.List.Lemmas",
  "kind": "theorem",
  "is_prop": true,
  "is_private": false,
  "is_to_dual_or_additive_twin": false,
  "twin_source": null,
  "level_params": ["u_1"],
  "type_telescope": [
    {"slot": "s0", "name": "α", "binder_info": "implicit", "type_sexp": "(sort (succ u_1))", "is_prop": false, "class_head": null, "shared_id": null, "deps": []}
  ],
  "stmt_raw_sexp": "...",
  "stmt_norm_sexp": "...",
  "proof_raw_dag_nodes": 241,
  "proof_raw_tree_nodes": 1765,
  "proof_c0_c4_sexp": "...",
  "proof_c0_c4_dag_nodes": 18,
  "proof_no_c15_sexp": "...",
  "proof_no_c15_dag_nodes": 65,
  "boilerplate_collapsed_nodes": 47,
  "cert_leaves": [{"id": "cert0", "tactic_family": "grind", "prop_sexp": "..."}],
  "used_consts": ["Eq.refl"],
  "surface_tokens_raw": 42,
  "surface_tokens_clean": 34,
  "heartbeats_clean": 1200,
  "info_spans": []
}
```
Required CLI flags for Lean `exporter`:
`exporter --modules-file <path.txt> --out <export.jsonl> --class-dag-out <class_dag.json> [--max-decls N] [--include-private false]`

## 5. Typeclass Inheritance DAG Schema (`artifacts/<phase>_class_dag.json`)
```json
{
  "classes": {
    "PartialOrder": {"parents": ["Preorder"], "projections": {"Preorder": "PartialOrder.toPreorder"}},
    "Preorder": {"parents": ["LE", "LT"], "projections": {"LE": "Preorder.toLE", "LT": "Preorder.toLT"}}
  },
  "to_dual_twins": {"le_sup_left": "inf_le_left"},
  "to_additive_twins": {}
}
```

## 6. Rust Engine CLI & Candidate Schema (`artifacts/<phase>_candidates_<method>.jsonl`)
Required CLI:
`mathabstract-engine --input <export.jsonl> --method <b0_stitch|b1_stitch|b2_lgg|dts_egau|no_c15_stitch> --out <candidates.jsonl> --metrics-out <metrics.json> [--max-arity 6] [--min-support 3] [--min-modules 2] [--max-enodes 500000] [--sat-iters 2]`

Candidate JSONL line:
```json
{
  "candidate_id": "dts_0001",
  "method": "dts_egau",
  "track": "proof_core",
  "pattern_sexp": "...",
  "type_sexp": null,
  "arity": 2,
  "slots": [{"slot": "h0", "type_sexp": null, "is_prop": false, "order": 0}],
  "required_classes": [],
  "matched_decls": [
    {"decl_name": "...", "module": "...", "subst": {"h0": "..."}, "transport_wrapper": "none", "witness_bits": 0.0, "saved_bits_est": 24.5}
  ],
  "pattern_bits": 18.2,
  "delta_m_skel_est": 55.3,
  "support_decls": 4,
  "support_modules": 2,
  "is_boilerplate_pattern": false
}
```

## 7. Lean Verifier CLI & Verified Output Schema (`artifacts/<phase>_verified_<method>.jsonl`)
Required CLI:
`verifier --candidates <candidates.jsonl> --export <export.jsonl> --class-dag <class_dag.json> --out <verified.jsonl> [--check-dedup true] [--max-candidates 50]`

Verified JSONL line:
```json
{
  "candidate_id": "dts_0001",
  "method": "dts_egau",
  "lean_decl_code": "...",
  "weakened_classes": [],
  "diamond_instances_pass": true,
  "kernel_pass": true,
  "sorry_free": true,
  "axioms": ["propext"],
  "dedup_stage": "Brand-New-Lemma",
  "dedup_hit": null,
  "rewritten_decls": [
    {"decl_name": "...", "module": "...", "kernel_pass": true, "expr_const_present": true, "delta_m_skel": 54.1, "delta_m_surf": 22.0, "delta_heartbeats_pct": 2.3}
  ],
  "holdout_in_hits": [],
  "holdout_ood_hits": [],
  "transferred_theorems": [],
  "nontriviality_tier": "L2",
  "admissible": true,
  "reject_reason": null
}
```
