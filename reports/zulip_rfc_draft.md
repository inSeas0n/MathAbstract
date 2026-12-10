# Draft Zulip RFC — `SetLike.DirectedSupClosed`

> **Human-Authoring Notice (Mathlib4 AI Policy):** This file is a local working draft prepared as a starting outline. Before posting to `#mathlib4` on `leanprover.zulipchat.com`, review, edit into your own words, and post manually under your own account; tag any subsequent upstream PRs with the `LLM-generated` label as appropriate.

---

**Stream:** `#mathlib4`
**Topic:** `RFC: SetLike.DirectedSupClosed (Prop mixin + IsCompactlyGenerated across 30+ subobject types)`

Hi everyone,

While auditing directed-supremum boilerplate across `SetLike` complete lattices, I noticed that ~25+ subobject types (`Subsemigroup`, `Submonoid`, `Subgroup`, `Subsemiring`, `Subring`, `Submodule`, `Subalgebra`, `Subfield`, `IntermediateField`, `Order.Ideal`, `FirstOrder.Language.Substructure`, etc.) each re-prove the same family of lemmas (`coe_sSup_of_directed`, `mem_sSup_of_directed`, `coe_iSup_of_directed`, `mem_iSup_of_directed`, `coe_iSup_of_chain`, `mem_iSup_of_chain`, `coe_iSup_of_monotone`, `mem_iSup_of_monotone`) with nearly identical proofs. Meanwhile, only **3** concrete `SetLike` subobject types on `master` (`Submodule`, `LieSubmodule`, `IntermediateField`) currently have an `IsCompactlyGenerated` instance, even though Birkhoff–Frink applies uniformly to all of them.

### Proposal

Introduce a 1-axiom `Prop`-valued mixin on top of `SetLike` + `SupSet` (using `sSup` rather than indexed `iSup` to avoid universe-trapping `ι`, and living strictly in `Prop` to eliminate typeclass data diamonds):

```lean
class SetLike.DirectedSupClosed (A B : Type*) [SetLike A B] [SupSet A] : Prop where
  coe_sSup_of_directed' :
    ∀ {S : Set A}, S.Nonempty → DirectedOn (· ≤ ·) S → (↑(sSup S) : Set B) = ⋃ s ∈ S, (s : Set B)
```

Split cleanly across low-import layers so early algebra files incur **`+0` transitive import bloat**:

1. **PR 1 (`Mathlib/Data/SetLike/DirectedSupClosed.lean`, `~157` transitive imports):**
   Defines `SetLike.DirectedSupClosed`, constructors (`of_mem_sSup_of_directed`, `of_coe_iSup_of_directed`, `of_coe_sSup_of_directed_of_mem`), all `coe`/`mem` `sSup`/`iSup`/chain/`Monotone`/`Directed` lemmas, and `coe_biSup_of_directedOn`. Adds **`+0` transitive imports** to `Mathlib.Algebra.Group.Subsemigroup.Membership`.
2. **PR 2 (`Mathlib/Order/CompactlyGenerated/SetLike.lean` + `UpperScottContinuous` bridge):**
   - `SetLike.upperScottContinuous_coe` (using `UpperScottContinuous` from `#45802`) and `SetLike.isCompactElement_iff_exists_finset`
   - `SetLike.isCompactlyGenerated_of_galoisInsertion`: proves `IsCompactlyGenerated A` once for every `DirectedSupClosed` `SetLike` complete lattice with a `GaloisInsertion` (`Subsemigroup.gi`, `Subgroup.gi`, `Subring.gi`, `Subalgebra.gi`, `Subfield.gi`, `FirstOrder.Language.Substructure.gi`, `Sublattice.gi`, `BooleanSubalgebra.gi`, `Order.Ideal.gi`, etc.), expanding concrete `SetLike` `IsCompactlyGenerated` instances from **3 → 33** (`+30` new instances, zero diamond collisions with existing `Submodule` / `LieSubmodule` / `IntermediateField`).
3. **PRs 3–6 (domain adoption & boilerplate deletion):**
   Register instances and collapse existing 3–6 line proof bodies into 1-line delegations to `SetLike.*`. On live `master` (`adb3e4e397d5`, `IsMemLE` from `#44353` + `UpperScottContinuous` from `#45802`), replacing 25 existing proofs across just 6 files (`Subsemigroup`, `Submonoid`, `Subgroup`, `Subring`, `Subalgebra`, `Subfield`) cuts **94 → 25 proof-body lines (`-69` net lines, `-73.4%`)** with `+0` new imports.
4. **Sharpness / non-examples:**
   - `Closeds ℝ` has a `GaloisInsertion` (`Closeds.gi`) yet fails `DirectedSupClosed` (`⋃ n, [1/(n+1), 1] = (0, 1]`).
   - `Opens ℝ` is `DirectedSupClosed` yet fails `IsCompactlyGenerated` (showing the `GaloisInsertion` / `InfClosed` hypothesis cannot be dropped).

### Questions for Maintainers

1. **Module placement & naming:** Does `Mathlib/Order/Lattice/SetLike.lean` (alongside `#44353`'s `IsMemLE`) or a dedicated `Mathlib/Data/SetLike/DirectedSupClosed.lean` fit better with the current `SetLike` refactor?
2. **Replacement style:** In downstream files (`Subgroup`, `Subring`, `Subalgebra`, etc.), would maintainers prefer keeping the existing lemma names as 1-line wrappers (`SetLike.coe_sSup_of_directed hne hdir`) to avoid breaking callers, or deprecating aliases?
3. **Follow-up scope:** Would an orthogonal dual `Prop` mixin `SetLike.InfClosed` (arbitrary `sInf` preservation + Moore closure equivalence, which together with `DirectedSupClosed` gives Galois-insertion-free Birkhoff–Frink and a universal `WellFoundedGT ↔ ∀ a, ∃ t : Finset B, closure t = a` theorem) be welcome as a separate follow-up after PR 1–2 land?

Reference prototype & diff table: `https://github.com/inSeas0n/MathAbstract` (`mathlib4_pr/PR_ROADMAP.md`, `reports/upstream_master_diff_demo.md`).
