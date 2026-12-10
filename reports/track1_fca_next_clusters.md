# Track-1 FCA Discovery Report: Next Highest-ROI Mathlib4 `SetLike` Mixins

- **Live Mathlib4 corpus audited:** `v4.36.0` (`44` `SetLike` families / `39` root families excluding `@[to_additive]` twins; `13,242` exported live declarations mined via zero-hardcoded Lean 4 `MetaM`).
- **Live upstream `mathlib4` `master` collision check:** `leanprover-community/mathlib4@adb3e4e397d5a792c064853eeac13f4df035a2bd` (`2026-12-10`, `v4.37.0-rc2`) — `0` upstream hits for `SetLike.InfClosed`, `SetLike.coe_sInf`, `CompleteInfClosed`, `SetLike.mooreClosure`, `SetLike.gc_map_comap_of_coe`, or `SetLike.wellFoundedGT_iff_forall_exists_finset`.
- **Kernel-verified deliverable:** `mathlib4_pr_next/SetLikeNext/` (`3` Lean 4 modules, `107` kernel declarations, `100` theorems, `0` Batteries `#lint` issues, `0` warnings under `-D warningAsError=true -D autoImplicit=false`, standard axioms `{propext, Classical.choice, Quot.sound}` only, **`+0` transitive Mathlib4 import bloat** on Layer 0).

---

## 1. Unsupervised Track-1 FCA Cluster Ranking (`13,242` Declarations)

Running MathAbstract's Duquenne–Guigues stem basis (`FormalContext.duquenne_guigues_basis`) and near-implication transfer detector (`detect_near_implication_transfers`) across all `39` root `SetLike` families surfaced five distinct abstraction clusters beyond `SetLike.DirectedSupClosed`:

| Rank | Cluster | Root Families (`All`) | Present Cells | Empty Cells | DG Stem Implications | Near-Transfers | Top Repeated Lemmas (Root Count) |
|---|---|---:|---:|---:|---:|---:|---|
| **1** | **`SetLike.InfClosed` (Moore Closure)** | `29` (`34`) | `170` | `62` | `12` | `47` | `coe_inf` (25), `coe_sInf` (22), `coe_top` (22), `mem_top` (22), `coe_iInf` (21), `mem_inf` (21), `mem_sInf` (19), `mem_iInf` (18) |
| **2** | **`SetLike.MapComap` (Galois Transport)** | `28` (`31`) | `366` | `446` | `59` | `29` | `map` (26), `coe_map` (24), `mem_map` (24), `comap` (22), `map_map` (21), `mem_comap` (20), `gc_map_comap` (19), `map_id` (19), `coe_comap` (17), `map_le_iff_le_comap` (16), `map_sup` (15), `comap_comap` (14) |
| **3** | `Closure_GI` | `19` (`22`) | `124` | `142` | `17` | `1` | `gi` (18), `closure` (11), `closure_le` (11), `subset_closure` (10), `closure_mono` (10), `closure_induction` (10) |
| **4** | `Copy_Range` | `21` (`25`) | `62` | `64` | `7` | `1` | `copy` (20), `copy_eq` (20), `coe_copy` (19) |
| **5** | `FG_Noetherian` | `5` (`7`) | `14` | `16` | `6` | `0` | `FG` (5), `fg_def` (3), `fg_bot` (3), `fg_iff_compact` (1) |

### Architectural Unification Insight

Clusters **#1 (`InfClosed`)**, **#3 (`Closure_GI`)**, and **#5 (`FG_Noetherian`)** collapse into one mathematical backbone when paired with MathAbstract's existing `SetLike.DirectedSupClosed`:

1. **Moore Closure Equivalence (`SetLikeNext.InfClosed`):**
   A `SetLike` complete lattice with concrete inclusion order is `SetLike.InfClosed` **if and only if** `SetLike.coe : A → Set B` admits a left-adjoint `GaloisInsertion` (`SetLike.infClosed_iff_exists_galoisInsertion`), with canonical Moore closure `SetLike.mooreClosure s = sInf {a : A | s ⊆ a}` and Galois insertion `SetLike.mooreGI`.
2. **Galois-Insertion-Free Birkhoff–Frink Theorem (`SetLikeNext.BirkhoffFrink`):**
   Combining the two 1-axiom `Prop` mixins `[InfClosed A B]` and `[DirectedSupClosed A B]` yields `IsCompactlyGenerated A` (`SetLike.isCompactlyGenerated_of_infClosed_directedSupClosed`) and `IsCompactElement a ↔ ∃ t : Finset B, mooreClosure (t : Set B) = a` without hand-constructing any `GaloisInsertion`.
3. **Universal Algebraic Noetherian / ACC Theorem (`SetLikeNext.BirkhoffFrink`):**
   Generalizes `isNoetherian_iff_fg` across every algebraic, logical, geometric, and order-theoretic subobject lattice (`SetLike.wellFoundedGT_iff_forall_isCompactElement`, `wellFoundedGT_iff_forall_exists_finset_of_gi`, `wellFoundedGT_iff_forall_exists_finset`):
   `WellFoundedGT A ↔ ∀ a : A, IsCompactElement a ↔ ∀ a : A, ∃ t : Finset B, mooreClosure (t : Set B) = a`.
4. **Zero-Typeclass `MapComap` Galois Transport (`SetLikeNext.MapComap`):**
   Because subobject morphisms span `→ₙ*`, `→*`, `→+*`, `→ₗ[R]`, `→ₐ[R]`, `→ₗ⁅R⁆`, `LatticeHom`, `L.Hom`, etc., introducing a morphism typeclass risks TC search diamonds. Instead, `MapComap` factors **23** universal lemmas directly from two carrier hypotheses `(hmap : ∀ p, (map p : Set B') = f '' p)` and `(hcomap : ∀ q, (comap q : Set B) = f ⁻¹' q)` — adding **0** new typeclasses and **`+0`** transitive imports.

---

## 2. Complete 2×2 Orthogonal Sharpness Separation

`SetLikeNext.BirkhoffFrink` proves that `SetLike.InfClosed` and `SetLike.DirectedSupClosed` are strictly independent axioms:

| `InfClosed` | `DirectedSupClosed` | Concrete Kernel-Verified Witness | Key Property |
|---|---|---|---|
| **Yes (1)** | **Yes (1)** | `32` algebraic, logic, geometry, & order families (`Subsemigroup`, `Subgroup`, `Subring`, `Submodule`, `Subfield`, `L.Substructure`, `Sublattice`, `Order.Ideal`, `LowerSet`, …) | `IsCompactlyGenerated` + Universal ACC ↔ FG |
| **Yes (1)** | **No (0)** | `TopologicalSpace.Closeds ℝ` (`closeds_real_infClosed_and_not_directedSupClosed`) | Moore closure system, non-finitary (`⋃ n, [1/(n+1), 1]`) |
| **No (0)** | **Yes (1)** | `TopologicalSpace.Opens ℝ` (`opens_real_not_infClosed_and_directedSupClosed`) | Directed-sup-closed, fails `InfClosed` (`⋂ n, (-1/(n+1), 1/(n+1)) = {0}`) and fails `IsCompactlyGenerated` |
| **No (0)** | **No (0)** | `UpperSet Bool` (`upperSet_bool_not_infClosed_and_not_directedSupClosed`) | Reversed order (`⊤ = ∅`, `⊥ = univ`), fails both |

---

## 3. Kernel-Verified Module Inventory & Import-Bloat Audit

| Module | Lines | Max Col | Declared Theorems (`+ to_additive`) | Transitive Mathlib Imports | Delta vs `Subsemigroup.Membership` (`206`) | Key Deliverables |
|---|---:|---:|---:|---:|---:|---|
| `SetLikeNext/InfClosed.lean` | `227` | `100` | `19` (`+0`) | `191` | **`+0`** | `Prop` mixin `SetLike.InfClosed`, 3 constructors, `coe/mem_{sInf,iInf,biInf,inf,top}`, 4 forgetful `map_*_of_coe`, full Moore Closure Theorem |
| `SetLikeNext/MapComap.lean` | `274` | `100` | `23` (`+0`) | `191` | **`+0`** | Zero-typeclass `gc_map_comap_of_coe`, `map_le_iff_le_comap_of_coe`, monotonicity, `bot/top/sup/inf/sSup/iSup/sInf/iInf`, adjunction, `map_closure`, `id/comp` functoriality |
| `SetLikeNext/BirkhoffFrink.lean` | `376` | `99` | `20` (`+3`) | umbrella | N/A | GI-free Birkhoff–Frink, Universal ACC/Noetherianity, 2×2 Sharpness Separation, **34** concrete `InfClosed` instances across 9 domains, **13** 1-line `MapComap` witnesses |

### Zero-Bloat Verification Across 11 Target Mathlib4 Modules

Both `SetLikeNext.InfClosed` (`191` transitive Mathlib4 imports) and `SetLikeNext.MapComap` (`191` transitive Mathlib4 imports) add **`+0`** transitive imports to every checked concrete subobject target:

- `Mathlib.Algebra.Group.Subsemigroup.Membership` (`206` -> `+0`)
- `Mathlib.Algebra.Group.Submonoid.Membership` (`1315` -> `+0`)
- `Mathlib.Algebra.Group.Subgroup.Basic` (`1315` -> `+0`)
- `Mathlib.Algebra.Ring.Subsemiring.Basic` (`1315` -> `+0`)
- `Mathlib.Algebra.Ring.Subring.Basic` (`1317` -> `+0`)
- `Mathlib.Algebra.Module.Submodule.Basic` (`1315` -> `+0`)
- `Mathlib.Algebra.Algebra.Subalgebra.Basic` (`1337` -> `+0`)
- `Mathlib.Algebra.Field.Subfield.Basic` (`1333` -> `+0`)
- `Mathlib.Order.Sublattice` (`1316` -> `+0`)
- `Mathlib.Order.Ideal` (`1317` -> `+0`)
- `Mathlib.Topology.Sets.Closeds` (`1319` -> `+0`)

### Verification Summary

- `lake build SetLikeNext.InfClosed SetLikeNext.MapComap SetLikeNext.BirkhoffFrink`: **PASS** (`0` errors, `0` warnings).
- `lake env lean -D warningAsError=true -D autoImplicit=false` on all 3 modules: **PASS (`ALL_3_STRICT_OK`)**.
- Kernel axiom, `Prop`-mixin, and Batteries `#lint` audit (`SETLIKENEXT_AUDIT_OK`):
  - `checked_decls=107`, `theorems=100`
  - `Lean.collectAxioms ⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` custom axioms)
  - `SetLike.InfClosed` strictly `Prop`-valued (`prop_mixin=true`)
  - Batteries `#lint` (`getChecks true none none` + `lintCore`): **`0` issues** (`lint_issues=0`; caught and generalized 3 unused arguments on `InfClosed.of_galoisInsertion`, `wellFoundedGT_iff_forall_exists_finset_of_gi`, and `LieSubmodule`'s `InfClosed` instance).
