# Draft Zulip RFC — `SetLike.DirectedSupClosed`

> **Human-Authoring Notice (Mathlib4 AI Policy):** This file is a local working draft prepared as a starting outline. Before posting to `#mathlib4` on `leanprover.zulipchat.com`, review, edit into your own words, and post manually under your own account; tag any subsequent upstream PRs with the `LLM-generated` label as appropriate.

---

**Stream:** `#mathlib4`
**Topic:** `RFC: SetLike.DirectedSupClosed & IsCompactlyGenerated`

Hi everyone,

While auditing directed-supremum boilerplate across `SetLike` complete lattices, I noticed that ~25+ subobject types (`Subsemigroup`, `Submonoid`, `Subgroup`, `Subsemiring`, `Subring`, `Submodule`, `Subalgebra`, `Subfield`, `IntermediateField`, `Order.Ideal`, `FirstOrder.Language.Substructure`, etc.) each re-prove the same family of lemmas (`coe_sSup_of_directed`, `mem_sSup_of_directed`, `coe_iSup_of_directed`, `mem_iSup_of_directed`, `coe_iSup_of_chain`, `mem_iSup_of_chain`, `coe_iSup_of_monotone`, `mem_iSup_of_monotone`) with nearly identical proofs. Meanwhile, only **3** concrete `SetLike` subobject types on `master` (`Submodule`, `LieSubmodule`, `IntermediateField`) currently have an `IsCompactlyGenerated` instance, even though Birkhoff–Frink applies uniformly to all of them.

### Proposal

Introduce a 1-axiom `Prop`-valued mixin on top of `SetLike` + `LE` + `SupSet` (using `sSup` rather than indexed `iSup` to avoid universe-trapping `ι`, omitting `outParam` on `B` following `Mathlib/Basic/SetLike/Basic.lean`, and living strictly in `Prop` to eliminate typeclass data diamonds):

```lean
class SetLike.DirectedSupClosed (A B : Type*) [SetLike A B] [LE A] [SupSet A] : Prop where
  coe_sSup_of_directedOn' :
    ∀ {S : Set A}, S.Nonempty → DirectedOn (· ≤ ·) S →
      ((sSup S : A) : Set B) = ⋃ s ∈ S, (s : Set B)
```

Split cleanly across low-import layers so early algebra files incur **`+0` transitive import bloat** (live compiling prototype against `master` `b1d3a32`, Lean `v4.37.0-rc2`, `0` warnings under `-D warningAsError=true -D autoImplicit=false`, `0` Batteries `#lint` errors across all 73 declarations + 43 auto-generated × 14 linters):

1. **PR 1 (`Mathlib/Order/CompleteLattice/DirectedSupClosed.lean`, `+ Mathlib/Algebra/Group/Subsemigroup/DirectedSupClosed.lean`):**
   Defines `SetLike.DirectedSupClosed`, constructors (`of_coe_iSup`, `of_mem_sSup`, `of_mem_iSup`, `of_exists_coe_eq_biUnion`, `of_coe_sSup`), all `coe`/`mem` `sSup`/`iSup`/chain/`Monotone`/`Directed` lemmas, `coe_biSup_of_directedOn`, forgetful-map preservation (`map_sSup_of_directedOn`, `map_iSup_of_directed`), and the generic `isMulCommutative_iSup` / `isAddCommutative_iSup` algebra layer. Adds **`+0` transitive imports** to `Mathlib.Algebra.Group.Subsemigroup.Membership`.
2. **PR 2 (`DirectedSupClosed/Scott.lean`, `DirectedSupClosed/Finset.lean`, `DirectedSupClosed/CompactlyGenerated.lean`):**
   - `SetLike.upperScottContinuous_coe` (using `UpperScottContinuous` from `#45802`) and `SetLike.mem_iSup_iff_exists_finset` / `SetLike.coe_iSup_eq_iUnion_finset_coe_biSup`
   - `SetLike.isCompactlyGenerated_of_galoisInsertion`: proves `IsCompactlyGenerated A` once for every `DirectedSupClosed` `SetLike` complete lattice with a `GaloisInsertion` (`Subsemigroup.gi`, `Subgroup.gi`, `Subring.gi`, `Subalgebra.gi`, `Subfield.gi`, `FirstOrder.Language.Substructure.gi`, `Sublattice.gi`, `BooleanSubalgebra.gi`, `Order.Ideal.gi`, etc.), expanding concrete `SetLike` `IsCompactlyGenerated` instances from **3 → 33** (`+30` new instances, zero diamond collisions with existing `Submodule` / `LieSubmodule` / `IntermediateField`).
3. **PRs 3–6 (domain adoption & boilerplate deletion):**
   Register instances and collapse existing 3–10 line proof bodies into 1-line delegations to `SetLike.*`. In Commit 2 (`d51d3b9`) of the live branch below, refactoring just 6 core `master` files (`Subsemigroup/Membership`, `Submonoid/Membership`, `Subgroup/Lattice`, `LinearAlgebra/Span/Basic`, `Algebra/Lie/Submodule`, `FieldTheory/IntermediateField/Adjoin/Basic`) yields **`+71 / -89` (`-18` net lines)** even while adding all 6 new `SetLike.DirectedSupClosed` instances and imports, with zero breaking signature changes and `6/6` strict PASS.
4. **Sharpness / non-examples:**
   - `Closeds ℝ` has a `GaloisInsertion` (`Closeds.gi`) yet fails `DirectedSupClosed` (`⋃ n, [1/(n+1), 1] = (0, 1]`).
   - `Opens ℝ` is `DirectedSupClosed` yet fails `IsCompactlyGenerated` (showing the `GaloisInsertion` / `InfClosed` hypothesis cannot be dropped).

### Questions for Maintainers

1. **Module placement & naming:** Does `Mathlib/Order/CompleteLattice/DirectedSupClosed.lean` (plus `Scott` / `Finset` / `CompactlyGenerated` submodules) or `Mathlib/Order/Lattice/SetLike.lean` (alongside `#44353`'s `IsMemLE`) fit better with the current `SetLike` refactor?
2. **Replacement style:** In downstream files (`Subgroup`, `Subring`, `Subalgebra`, etc.), would maintainers prefer keeping the existing lemma names as 1-line wrappers (`SetLike.coe_iSup_of_directed hS`) to avoid breaking callers, or deprecating aliases?
3. **Follow-up scope:** Would an orthogonal dual `Prop` mixin `SetLike.InfClosed` (arbitrary `sInf` preservation + Moore closure equivalence, which together with `DirectedSupClosed` gives Galois-insertion-free Birkhoff–Frink and a universal `WellFoundedGT ↔ ∀ a, ∃ t : Finset B, closure t = a` theorem) be welcome as a separate follow-up after PR 1–2 land?

Live compiling Mathlib4 diff (`master` `b1d3a32`, `v4.37.0-rc2`, 2 commits — `3f68331` pure additive core + `d51d3b9` 6-file proof-deletion demo):
- `https://github.com/leanprover-community/mathlib4/compare/master...inSeas0n:mathlib4:feat/setlike-directed-sup-closed`
- Companion roadmap & audit repo: `https://github.com/inSeas0n/MathAbstract` (`mathlib4_pr/PR_ROADMAP.md`, `reports/upstream_master_diff_demo.md`).
