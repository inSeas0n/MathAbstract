/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Order.Directed

/-!
# Directed Suprema of `SetLike` Complete Lattices

This file defines the `Prop`-valued mixin typeclass `SetLike.DirectedSupClosed A B`, asserting that
the carrier coercion `(· : A → Set B)` commutes with nonempty directed suprema.

Across Mathlib, algebraic and model-theoretic subobject complete lattices (`Subsemigroup`,
`Submonoid`, `Subgroup`, `Subsemiring`, `Subring`, `NonUnitalSubsemiring`, `NonUnitalSubring`,
`Submodule`, `Subalgebra`, `NonUnitalSubalgebra`, `NonUnitalStarSubalgebra`, `Subfield`,
`IntermediateField`, `FirstOrder.Language.Substructure`, among others) duplicate nearly identical
proofs of `coe_sSup_of_directedOn`, `mem_sSup_of_directedOn`, `coe_iSup_of_directed`,
`mem_iSup_of_directed`, `coe_iSup_of_chain`, `mem_iSup_of_chain`, and
`coe_iSup_eq_iUnion_finset_coe_biSup`. Factoring these results behind a single `Prop`-valued mixin
eliminates boilerplate while avoiding typeclass diamonds by kernel proof irrelevance.

## Main definitions

* `SetLike.DirectedSupClosed`: `Prop`-valued mixin stating that nonempty directed suprema in a
  `SetLike` complete lattice have carrier equal to the set-theoretic union of their members.

## Main results

* `SetLike.DirectedSupClosed.of_coe_iSup`: constructor from a family's `coe_iSup_of_directed`.
* `SetLike.DirectedSupClosed.of_mem_sSup`: constructor from a family's `mem_sSup_of_directedOn`.
* `SetLike.coe_sSup_of_directedOn` and `SetLike.mem_sSup_of_directedOn`: carrier and membership
  characterizations of nonempty directed `sSup`.
* `SetLike.coe_iSup_of_directed` and `SetLike.mem_iSup_of_directed`: carrier and membership
  characterizations of nonempty directed `iSup`.
* `SetLike.coe_iSup_of_chain` and `SetLike.mem_iSup_of_chain`: specializations to monotone
  `ℕ`-indexed chains.
* `SetLike.coe_iSup_eq_iUnion_finset_coe_biSup` and `SetLike.mem_iSup_iff_exists_finset`:
  arbitrary suprema expressed as directed unions over finite subfamilies.

## Implementation notes

Following `Mathlib/Basic/SetLike/Basic.lean`, `B` is **not** marked as an output parameter on
`SetLike.DirectedSupClosed` because `SetLike A B` already supplies `B` during typeclass synthesis.
Formulating the primitive axiom on `sSup` avoids universe-trapping the index type `ι` in
`coe_iSup_of_directed`.

## Tags

subobjects, SetLike, directed supremum, complete lattice
-/

@[expose] public section

namespace SetLike

/-- A `Prop`-valued mixin class for a `SetLike` complete lattice whose carrier coercion commutes
with nonempty directed suprema. -/
class DirectedSupClosed (A B : Type*) [SetLike A B] [CompleteLattice A] : Prop where
  /-- The carrier of a nonempty directed `sSup` is the union of the carriers of its elements. -/
  coe_sSup_of_directedOn' :
    ∀ {S : Set A}, S.Nonempty → DirectedOn (· ≤ ·) S →
      ((sSup S : A) : Set B) = ⋃ s ∈ S, (s : Set B)

namespace DirectedSupClosed

universe u v

/-- Construct `SetLike.DirectedSupClosed` from a `coe_iSup_of_directed` theorem. -/
theorem of_coe_iSup {A : Type u} {B : Type v} [SetLike A B] [CompleteLattice A]
    (h : ∀ {ι : Type u} [Nonempty ι] {S : ι → A}, Directed (· ≤ ·) S →
      ((⨆ i, S i : A) : Set B) = ⋃ i, (S i : Set B)) :
    DirectedSupClosed A B where
  coe_sSup_of_directedOn' {S} hne hdir := by
    have : Nonempty S := hne.to_subtype
    rw [sSup_eq_iSup', h hdir.directed_val]
    ext x
    simp

/-- Construct `SetLike.DirectedSupClosed` from a `mem_sSup_of_directedOn` theorem. -/
theorem of_mem_sSup {A : Type u} {B : Type v} [SetLike A B] [CompleteLattice A]
    (h : ∀ {S : Set A}, S.Nonempty → DirectedOn (· ≤ ·) S →
      ∀ {x : B}, x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s) :
    DirectedSupClosed A B where
  coe_sSup_of_directedOn' hne hdir := by
    ext x
    simpa [Set.mem_iUnion, SetLike.mem_coe] using h hne hdir (x := x)

end DirectedSupClosed

section Universal

variable {A B : Type*} [SetLike A B] [CompleteLattice A] [DirectedSupClosed A B]

/-- The carrier of a nonempty directed `sSup` in a `DirectedSupClosed` lattice is the union of the
carriers of its elements. -/
theorem coe_sSup_of_directedOn {S : Set A} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S) :
    ((sSup S : A) : Set B) = ⋃ s ∈ S, (s : Set B) :=
  DirectedSupClosed.coe_sSup_of_directedOn' hSne hS

/-- An element belongs to a nonempty directed `sSup` iff it belongs to some member of the set. -/
theorem mem_sSup_of_directedOn {S : Set A} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S)
    {x : B} : x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s := by
  rw [← SetLike.mem_coe, coe_sSup_of_directedOn hSne hS]
  simp

/-- The carrier of a nonempty directed `iSup` in a `DirectedSupClosed` lattice is the union of the
carriers of its terms. -/
theorem coe_iSup_of_directed {ι : Sort*} [Nonempty ι] {S : ι → A}
    (hS : Directed (· ≤ ·) S) : ((⨆ i, S i : A) : Set B) = ⋃ i, (S i : Set B) := by
  rw [← sSup_range, coe_sSup_of_directedOn (Set.range_nonempty S) hS.directedOn_range]
  ext x
  simp

/-- An element belongs to a nonempty directed `iSup` iff it belongs to some term of the family. -/
theorem mem_iSup_of_directed {ι : Sort*} [Nonempty ι] {S : ι → A}
    (hS : Directed (· ≤ ·) S) {x : B} : x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hS]
  simp

/-- The carrier of the supremum of an `ℕ`-indexed monotone chain is the union of its carriers. -/
theorem coe_iSup_of_chain (a : ℕ →o A) : ((⨆ k, a k : A) : Set B) = ⋃ k, (a k : Set B) :=
  coe_iSup_of_directed a.monotone.directed_le

/-- An element belongs to the supremum of an `ℕ`-indexed monotone chain iff it belongs to some
term of the chain. -/
theorem mem_iSup_of_chain (a : ℕ →o A) {x : B} : x ∈ ⨆ k, a k ↔ ∃ k, x ∈ a k :=
  mem_iSup_of_directed a.monotone.directed_le

/-- The carrier of an arbitrary `iSup` is the directed union of the carriers of all finite
sub-suprema. -/
theorem coe_iSup_eq_iUnion_finset_coe_biSup {ι : Type*} (S : ι → A) :
    ((⨆ i, S i : A) : Set B) = ⋃ s : Finset ι, ((⨆ i ∈ s, S i : A) : Set B) := by
  have hEq : (⨆ i, S i : A) = ⨆ s : Finset ι, ⨆ i ∈ s, S i := by
    apply le_antisymm
    · refine iSup_le fun i => le_iSup_of_le {i} ?_
      exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_singleton_self i) le_rfl)
    · exact iSup_le fun s => iSup₂_le fun i _ => le_iSup S i
  have hDir : Directed (· ≤ ·) (fun s : Finset ι => ⨆ i ∈ s, S i) := by
    classical
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · exact iSup₂_le fun i hi =>
        le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_left t hi) le_rfl)
    · exact iSup₂_le fun i hi =>
        le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_right s hi) le_rfl)
  rw [hEq, coe_iSup_of_directed hDir]

/-- An element belongs to an arbitrary `iSup` iff it belongs to the supremum over some `Finset` of
indices. -/
theorem mem_iSup_iff_exists_finset {ι : Type*} (S : ι → A) {x : B} :
    x ∈ ⨆ i, S i ↔ ∃ s : Finset ι, x ∈ ⨆ i ∈ s, S i := by
  rw [← SetLike.mem_coe, coe_iSup_eq_iUnion_finset_coe_biSup]
  simp

end Universal

end SetLike
