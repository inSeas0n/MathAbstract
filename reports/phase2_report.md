# Phase 2 Report: Autonomous Structural Concept Invention (`SetLike.DirectedSupClosed`)

- **Data Source:** `live_mathlib4_export` | **Manifest SHA-256:** `419a86761691ccbcb6335504ff7b2ed98a4e7adfcac1564cfcc9f09060885e13`
- **Autonomously Discovered Families (`0` hardcoded discovery lists):** **`14`** (`FirstOrder.Language.Substructure, IntermediateField, NonUnitalStarSubalgebra, NonUnitalSubalgebra, NonUnitalSubring, NonUnitalSubsemiring, Subalgebra, Subfield, Subgroup, Submodule, Submonoid, Subring, Subsemigroup, Subsemiring`)
- **FCA Duquenne-Guigues Basis:** `7` universal implications (`10` full); recovered 1-axiom diamond-free `Prop` mixin `SetLike.DirectedSupClosed`
- **Generated Lean Artifact:** `lean_env/mathlib_scout/Generated/DirectedSupClosed.lean` (PR-ready core module: `mathlib4_pr/DirectedSupClosed.lean`)
  - Bridge `instance`s: **`14`** (including `FirstOrder.Language.Substructure`)
  - Universal theorems proved ONCE: **`8`**
  - Verified 1-line forwarding replacements: **`65`** (body tokens: `148` vs original `124958`)
  - Newly synthesized genuinely missing Mathlib4 theorems (`T_new`): **`45`**
- **Lean `v4.36.0` Kernel Compilation:** attempted=`True`, `rc=0`, elapsed=`20.97s`, `diamond_gate_ok=True`, `sorry_free=True`, `axioms=['Classical.choice', 'Quot.sound', 'propext']`

## Inverted Dependency Structure Recovered Automatically (`used_consts`)

- `FirstOrder.Language.Substructure`: `mem_only_missing_coe`
- `IntermediateField`: `coe_only_missing_mem`
- `NonUnitalStarSubalgebra`: `coe_only_missing_mem`
- `NonUnitalSubalgebra`: `coe_only_missing_mem`
- `NonUnitalSubring`: `independent_or_closure_base`
- `NonUnitalSubsemiring`: `independent_or_closure_base`
- `Subalgebra`: `coe_only_missing_mem`
- `Subfield`: `independent_or_closure_base`
- `Subgroup`: `mem_to_coe`
- `Submodule`: `coe_to_mem`
- `Submonoid`: `mem_to_coe`
- `Subring`: `independent_or_closure_base`
- `Subsemigroup`: `mem_to_coe`
- `Subsemiring`: `independent_or_closure_base`

