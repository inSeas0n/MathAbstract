/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import DirectedSupClosed.Algebra
public import DirectedSupClosed.CompactlyGenerated
public import DirectedSupClosed.Finset
public import DirectedSupClosed.Group
public import DirectedSupClosed.Ring
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# `DirectedSupClosed` and `IsCompactlyGenerated` for modules, algebras, star & Lie subobjects (PR 5)

This module equips the module, associative-algebra, star-algebra, and Lie hierarchies with
`SetLike.DirectedSupClosed`, supplies brand-new `IsCompactlyGenerated` instances for the five
families that lack them (`Subalgebra`, `NonUnitalSubalgebra`, `StarSubalgebra`,
`NonUnitalStarSubalgebra`, `LieSubalgebra`), and provides genuinely missing directed-supremum,
`Finset`, chain, commutativity, forgetful-map, and compactness theorems for:

* `Submodule` (which also covers `Ideal`!)
* `Subalgebra`
* `NonUnitalSubalgebra`
* `StarSubalgebra`
* `NonUnitalStarSubalgebra`
* `LieSubmodule`
* `LieSubalgebra`

Note: `Submodule` and `LieSubmodule` already carry `IsCompactlyGenerated` instances in Mathlib4, so
no duplicate instances are registered for them here (zero diamond risk).
-/

@[expose] public section

/-! ### `Submodule` (and `Ideal`) -/

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {ι : Sort*}

instance : SetLike.DirectedSupClosed (Submodule R M) M :=
  SetLike.DirectedSupClosed.of_mem_sSup fun hne hS _ ↦ mem_sSup_of_directed hne hS

/-- The underlying set of the supremum of a nonempty directed set of submodules is their union. -/
theorem coe_sSup_of_directedOn {S : Set (Submodule R M)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) :
    (↑(sSup S) : Set M) = ⋃ s ∈ S, (s : Set M) :=
  SetLike.coe_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed set of submodules iff it belongs to
one of them. -/
theorem mem_sSup_of_directedOn {S : Set (Submodule R M)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x : M} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  SetLike.mem_sSup_of_directedOn hne hS

/-- The underlying set of a nonempty directed indexed supremum over a predicate of submodules is the
indexed union. -/
theorem coe_biSup_of_directedOn {ι : Type*} {p : ι → Prop} (hp : ∃ i, p i)
    {S : ι → Submodule R M} (hS : DirectedOn (Function.onFun (· ≤ ·) S) {i | p i}) :
    ((⨆ i, ⨆ (_h : p i), S i : Submodule R M) : Set M) = ⋃ (i) (_h : p i), (S i : Set M) :=
  SetLike.coe_biSup_of_directedOn hp hS

/-- An element belongs to a nonempty directed indexed supremum over a predicate of submodules iff it
belongs to one of them. -/
theorem mem_biSup_of_directedOn {ι : Type*} {p : ι → Prop} (hp : ∃ i, p i)
    {S : ι → Submodule R M} (hS : DirectedOn (Function.onFun (· ≤ ·) S) {i | p i}) {x : M} :
    x ∈ ⨆ i, ⨆ (_h : p i), S i ↔ ∃ i, p i ∧ x ∈ S i :=
  SetLike.mem_biSup_of_directedOn hp hS

/-- The underlying set of any supremum of submodules is the union of the suprema of its finite
subsets. -/
theorem coe_sSup_eq_iUnion_finset_coe_biSup (S : Set (Submodule R M)) :
    (↑(sSup S) : Set M) =
      ⋃ (t : Finset (Submodule R M)) (_ : (t : Set (Submodule R M)) ⊆ S),
        (↑(⨆ s ∈ t, s) : Set M) :=
  SetLike.coe_sSup_eq_iUnion_finset_coe_biSup S

/-- A submodule is a compact element iff it is spanned by a `Finset`. -/
theorem isCompactElement_iff_exists_finset {p : Submodule R M} :
    IsCompactElement p ↔ ∃ t : Finset M, span R (t : Set M) = p :=
  SetLike.isCompactElement_iff_exists_finset (Submodule.gi R M)

/-- An element lies in `Submodule.span R s` iff it lies in the span of a `Finset` subset of `s`. -/
theorem mem_span_iff_exists_finset {s : Set M} {x : M} :
    x ∈ span R s ↔ ∃ t : Finset M, (t : Set M) ⊆ s ∧ x ∈ span R (t : Set M) :=
  SetLike.mem_closure_iff_exists_finset (Submodule.gi R M)

/-- `Submodule.toAddSubmonoid` preserves nonempty directed suprema. -/
theorem toAddSubmonoid_iSup_of_directed [Nonempty ι] {S : ι → Submodule R M}
    (hS : Directed (· ≤ ·) S) :
    (⨆ i, S i).toAddSubmonoid = ⨆ i, (S i).toAddSubmonoid :=
  SetLike.map_iSup_of_directed (f := Submodule.toAddSubmonoid) (fun _ ↦ rfl) hS

end Submodule

/-! ### `Subalgebra` -/

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {ι : Sort*}

instance : SetLike.DirectedSupClosed (Subalgebra R A) A :=
  SetLike.DirectedSupClosed.of_coe_iSup fun hS ↦ coe_iSup_of_directed hS

instance : IsCompactlyGenerated (Subalgebra R A) :=
  SetLike.isCompactlyGenerated_of_galoisInsertion (Algebra.gi (R := R) (A := A))

/-- The underlying set of the supremum of a nonempty directed set of subalgebras is their union. -/
theorem coe_sSup_of_directedOn {S : Set (Subalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) :
    (↑(sSup S) : Set A) = ⋃ s ∈ S, (s : Set A) :=
  SetLike.coe_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed set of subalgebras iff it belongs to
one of them. -/
theorem mem_sSup_of_directedOn {S : Set (Subalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x : A} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  SetLike.mem_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed family of subalgebras iff it belongs
to one of them. -/
theorem mem_iSup_of_directed [Nonempty ι] {S : ι → Subalgebra R A}
    (hS : Directed (· ≤ ·) S) {x : A} :
    x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i :=
  SetLike.mem_iSup_of_directed hS

/-- The underlying set of a nonempty directed indexed supremum over a predicate of subalgebras is
the indexed union. -/
theorem coe_biSup_of_directedOn {ι : Type*} {p : ι → Prop} (hp : ∃ i, p i)
    {S : ι → Subalgebra R A} (hS : DirectedOn (Function.onFun (· ≤ ·) S) {i | p i}) :
    ((⨆ i, ⨆ (_h : p i), S i : Subalgebra R A) : Set A) = ⋃ (i) (_h : p i), (S i : Set A) :=
  SetLike.coe_biSup_of_directedOn hp hS

/-- An element belongs to a nonempty directed indexed supremum over a predicate of subalgebras iff
it belongs to one of them. -/
theorem mem_biSup_of_directedOn {ι : Type*} {p : ι → Prop} (hp : ∃ i, p i)
    {S : ι → Subalgebra R A} (hS : DirectedOn (Function.onFun (· ≤ ·) S) {i | p i}) {x : A} :
    x ∈ ⨆ i, ⨆ (_h : p i), S i ↔ ∃ i, p i ∧ x ∈ S i :=
  SetLike.mem_biSup_of_directedOn hp hS

/-- The underlying set of the supremum of an `ℕ`-indexed chain of subalgebras is their union. -/
theorem coe_iSup_of_chain (a : ℕ →o Subalgebra R A) :
    ((⨆ k, a k : Subalgebra R A) : Set A) = ⋃ k, (a k : Set A) :=
  SetLike.coe_iSup_of_chain a

/-- An element belongs to the supremum of an `ℕ`-indexed chain of subalgebras iff it belongs to one
of them. -/
theorem mem_iSup_of_chain (a : ℕ →o Subalgebra R A) {x : A} :
    x ∈ ⨆ k, a k ↔ ∃ k, x ∈ a k :=
  SetLike.mem_iSup_of_chain a

/-- An element belongs to an indexed supremum of subalgebras iff it belongs to the supremum of a
finite subfamily. -/
theorem mem_iSup_iff_exists_finset {ι : Type*} (S : ι → Subalgebra R A) {x : A} :
    x ∈ ⨆ i, S i ↔ ∃ t : Finset ι, x ∈ ⨆ i ∈ t, S i :=
  SetLike.mem_iSup_iff_exists_finset S

/-- The underlying set of any supremum of subalgebras is the union of the suprema of its finite
subsets. -/
theorem coe_sSup_eq_iUnion_finset_coe_biSup (S : Set (Subalgebra R A)) :
    (↑(sSup S) : Set A) =
      ⋃ (t : Finset (Subalgebra R A)) (_ : (t : Set (Subalgebra R A)) ⊆ S),
        (↑(⨆ s ∈ t, s) : Set A) :=
  SetLike.coe_sSup_eq_iUnion_finset_coe_biSup S

/-- An element belongs to `sSup S` iff it belongs to the supremum of a finite subset of `S`. -/
theorem mem_sSup_iff_exists_finset (S : Set (Subalgebra R A)) {x : A} :
    x ∈ sSup S ↔ ∃ t : Finset (Subalgebra R A), (t : Set (Subalgebra R A)) ⊆ S ∧ x ∈ ⨆ s ∈ t, s :=
  SetLike.mem_sSup_iff_exists_finset S

/-- A subalgebra is a compact element iff it is generated by a `Finset`. -/
theorem isCompactElement_iff_exists_finset {S : Subalgebra R A} :
    IsCompactElement S ↔ ∃ t : Finset A, Algebra.adjoin R (t : Set A) = S :=
  SetLike.isCompactElement_iff_exists_finset (Algebra.gi (R := R) (A := A))

/-- An element lies in `Algebra.adjoin R s` iff it lies in the adjoin of a `Finset` subset of
`s`. -/
theorem mem_adjoin_iff_exists_finset {s : Set A} {x : A} :
    x ∈ Algebra.adjoin R s ↔ ∃ t : Finset A, (t : Set A) ⊆ s ∧ x ∈ Algebra.adjoin R (t : Set A) :=
  SetLike.mem_closure_iff_exists_finset (Algebra.gi (R := R) (A := A))

/-- The supremum of a nonempty directed set of commutative subalgebras is commutative. -/
theorem isMulCommutative_sSup {S : Set (Subalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) [∀ s : S, IsMulCommutative s.1] :
    IsMulCommutative (sSup S : Subalgebra R A) :=
  SetLike.isMulCommutative_sSup hne hS

/-- `Subalgebra.toSubsemiring` preserves nonempty directed suprema. -/
theorem toSubsemiring_iSup_of_directed [Nonempty ι] {S : ι → Subalgebra R A}
    (hS : Directed (· ≤ ·) S) :
    (⨆ i, S i).toSubsemiring = ⨆ i, (S i).toSubsemiring :=
  SetLike.map_iSup_of_directed (f := Subalgebra.toSubsemiring) (fun _ ↦ rfl) hS

end Subalgebra

/-! ### `NonUnitalSubalgebra` -/

namespace NonUnitalSubalgebra

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {ι : Sort*}

instance : SetLike.DirectedSupClosed (NonUnitalSubalgebra R A) A :=
  SetLike.DirectedSupClosed.of_coe_iSup fun hS ↦ coe_iSup_of_directed hS

instance : IsCompactlyGenerated (NonUnitalSubalgebra R A) :=
  SetLike.isCompactlyGenerated_of_galoisInsertion (NonUnitalAlgebra.gi (R := R) (A := A))

/-- The underlying set of the supremum of a nonempty directed set of non-unital subalgebras is their
union. -/
theorem coe_sSup_of_directedOn {S : Set (NonUnitalSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) :
    (↑(sSup S) : Set A) = ⋃ s ∈ S, (s : Set A) :=
  SetLike.coe_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed set of non-unital subalgebras iff it
belongs to one of them. -/
theorem mem_sSup_of_directedOn {S : Set (NonUnitalSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x : A} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  SetLike.mem_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed family of non-unital subalgebras iff
it belongs to one of them. -/
theorem mem_iSup_of_directed [Nonempty ι] {S : ι → NonUnitalSubalgebra R A}
    (hS : Directed (· ≤ ·) S) {x : A} :
    x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i :=
  SetLike.mem_iSup_of_directed hS

/-- An element belongs to an indexed supremum of non-unital subalgebras iff it belongs to a finite
subfamily supremum. -/
theorem mem_iSup_iff_exists_finset {ι : Type*} (S : ι → NonUnitalSubalgebra R A) {x : A} :
    x ∈ ⨆ i, S i ↔ ∃ t : Finset ι, x ∈ ⨆ i ∈ t, S i :=
  SetLike.mem_iSup_iff_exists_finset S

/-- A non-unital subalgebra is a compact element iff it is generated by a `Finset`. -/
theorem isCompactElement_iff_exists_finset {S : NonUnitalSubalgebra R A} :
    IsCompactElement S ↔ ∃ t : Finset A, NonUnitalAlgebra.adjoin R (t : Set A) = S :=
  SetLike.isCompactElement_iff_exists_finset (NonUnitalAlgebra.gi (R := R) (A := A))

/-- The supremum of a nonempty directed set of commutative non-unital subalgebras is
commutative. -/
theorem isMulCommutative_sSup {S : Set (NonUnitalSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) [∀ s : S, IsMulCommutative s.1] :
    IsMulCommutative (sSup S : NonUnitalSubalgebra R A) :=
  SetLike.isMulCommutative_sSup hne hS

end NonUnitalSubalgebra

/-! ### `StarSubalgebra` -/

namespace StarSubalgebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
  [Algebra R A] [StarModule R A] {ι : Sort*}

instance : SetLike.DirectedSupClosed (StarSubalgebra R A) A :=
  SetLike.DirectedSupClosed.of_coe_iSup fun hS ↦ coe_iSup_of_directed hS

instance : IsCompactlyGenerated (StarSubalgebra R A) :=
  SetLike.isCompactlyGenerated_of_galoisInsertion (StarAlgebra.gi (R := R) (A := A))

/-- The underlying set of the supremum of a nonempty directed set of star subalgebras is their
union. -/
theorem coe_sSup_of_directedOn {S : Set (StarSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) :
    (↑(sSup S) : Set A) = ⋃ s ∈ S, (s : Set A) :=
  SetLike.coe_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed set of star subalgebras iff it belongs
to one of them. -/
theorem mem_sSup_of_directedOn {S : Set (StarSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x : A} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  SetLike.mem_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed family of star subalgebras iff it
belongs to one of them. -/
theorem mem_iSup_of_directed [Nonempty ι] {S : ι → StarSubalgebra R A}
    (hS : Directed (· ≤ ·) S) {x : A} :
    x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i :=
  SetLike.mem_iSup_of_directed hS

/-- An element belongs to an indexed supremum of star subalgebras iff it belongs to a finite
subfamily supremum. -/
theorem mem_iSup_iff_exists_finset {ι : Type*} (S : ι → StarSubalgebra R A) {x : A} :
    x ∈ ⨆ i, S i ↔ ∃ t : Finset ι, x ∈ ⨆ i ∈ t, S i :=
  SetLike.mem_iSup_iff_exists_finset S

/-- A star subalgebra is a compact element iff it is generated by a `Finset`. -/
theorem isCompactElement_iff_exists_finset {S : StarSubalgebra R A} :
    IsCompactElement S ↔ ∃ t : Finset A, StarAlgebra.adjoin R (t : Set A) = S :=
  SetLike.isCompactElement_iff_exists_finset (StarAlgebra.gi (R := R) (A := A))

/-- The supremum of a nonempty directed set of commutative star subalgebras is commutative. -/
theorem isMulCommutative_sSup {S : Set (StarSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) [∀ s : S, IsMulCommutative s.1] :
    IsMulCommutative (sSup S : StarSubalgebra R A) :=
  SetLike.isMulCommutative_sSup hne hS

/-- `StarSubalgebra.toSubalgebra` preserves nonempty directed suprema. -/
theorem toSubalgebra_iSup_of_directed [Nonempty ι] {S : ι → StarSubalgebra R A}
    (hS : Directed (· ≤ ·) S) :
    (⨆ i, S i).toSubalgebra = ⨆ i, (S i).toSubalgebra :=
  SetLike.map_iSup_of_directed (f := StarSubalgebra.toSubalgebra) (fun _ ↦ rfl) hS

end StarSubalgebra

/-! ### `NonUnitalStarSubalgebra` -/

namespace NonUnitalStarSubalgebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A] {ι : Sort*}

instance : SetLike.DirectedSupClosed (NonUnitalStarSubalgebra R A) A :=
  SetLike.DirectedSupClosed.of_coe_iSup fun hS ↦ coe_iSup_of_directed hS

instance : IsCompactlyGenerated (NonUnitalStarSubalgebra R A) :=
  SetLike.isCompactlyGenerated_of_galoisInsertion (NonUnitalStarAlgebra.gi (R := R) (A := A))

/-- The underlying set of the supremum of a nonempty directed set of non-unital star subalgebras is
their union. -/
theorem coe_sSup_of_directedOn {S : Set (NonUnitalStarSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) :
    (↑(sSup S) : Set A) = ⋃ s ∈ S, (s : Set A) :=
  SetLike.coe_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed set of non-unital star subalgebras iff
it belongs to one of them. -/
theorem mem_sSup_of_directedOn {S : Set (NonUnitalStarSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x : A} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  SetLike.mem_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed family of non-unital star subalgebras
iff it belongs to one of them. -/
theorem mem_iSup_of_directed [Nonempty ι] {S : ι → NonUnitalStarSubalgebra R A}
    (hS : Directed (· ≤ ·) S) {x : A} :
    x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i :=
  SetLike.mem_iSup_of_directed hS

/-- An element belongs to an indexed supremum of non-unital star subalgebras iff it belongs to a
finite subfamily supremum. -/
theorem mem_iSup_iff_exists_finset {ι : Type*} (S : ι → NonUnitalStarSubalgebra R A) {x : A} :
    x ∈ ⨆ i, S i ↔ ∃ t : Finset ι, x ∈ ⨆ i ∈ t, S i :=
  SetLike.mem_iSup_iff_exists_finset S

/-- A non-unital star subalgebra is a compact element iff it is generated by a `Finset`. -/
theorem isCompactElement_iff_exists_finset {S : NonUnitalStarSubalgebra R A} :
    IsCompactElement S ↔ ∃ t : Finset A, NonUnitalStarAlgebra.adjoin R (t : Set A) = S :=
  SetLike.isCompactElement_iff_exists_finset (NonUnitalStarAlgebra.gi (R := R) (A := A))

/-- The supremum of a nonempty directed set of commutative non-unital star subalgebras is
commutative. -/
theorem isMulCommutative_sSup {S : Set (NonUnitalStarSubalgebra R A)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) [∀ s : S, IsMulCommutative s.1] :
    IsMulCommutative (sSup S : NonUnitalStarSubalgebra R A) :=
  SetLike.isMulCommutative_sSup hne hS

end NonUnitalStarSubalgebra

/-! ### `LieSubmodule` -/

namespace LieSubmodule

variable {R L M : Type*} [CommRing R] [LieRing L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] {ι : Sort*}

instance : SetLike.DirectedSupClosed (LieSubmodule R L M) M :=
  SetLike.DirectedSupClosed.of_exists_coe_eq_biUnion fun {S} hne hS ↦ by
    obtain ⟨N₀, hN₀⟩ := hne
    refine ⟨{ carrier := ⋃ N ∈ S, (N : Set M)
              add_mem' := fun hx hy ↦ ?_
              zero_mem' := Set.mem_biUnion hN₀ N₀.zero_mem
              smul_mem' := fun c _ hx ↦ ?_
              lie_mem := fun hx ↦ ?_ }, rfl⟩
    · simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx hy ⊢
      obtain ⟨N₁, hN₁, hx₁⟩ := hx
      obtain ⟨N₂, hN₂, hy₂⟩ := hy
      obtain ⟨K, hK, h₁, h₂⟩ := hS N₁ hN₁ N₂ hN₂
      exact ⟨K, hK, K.add_mem (h₁ hx₁) (h₂ hy₂)⟩
    · simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx ⊢
      obtain ⟨N, hN, hxN⟩ := hx
      exact ⟨N, hN, N.smul_mem c hxN⟩
    · simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx ⊢
      obtain ⟨N, hN, hxN⟩ := hx
      exact ⟨N, hN, N.lie_mem hxN⟩

/-- The underlying set of the supremum of a nonempty directed set of Lie submodules is their
union. -/
theorem coe_sSup_of_directedOn {S : Set (LieSubmodule R L M)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) :
    (↑(sSup S) : Set M) = ⋃ N ∈ S, (N : Set M) :=
  SetLike.coe_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed set of Lie submodules iff it belongs
to one of them. -/
theorem mem_sSup_of_directedOn {S : Set (LieSubmodule R L M)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x : M} :
    x ∈ sSup S ↔ ∃ N ∈ S, x ∈ N :=
  SetLike.mem_sSup_of_directedOn hne hS

/-- The underlying set of the supremum of a nonempty directed family of Lie submodules is their
union. -/
theorem coe_iSup_of_directed [Nonempty ι] {N : ι → LieSubmodule R L M}
    (hN : Directed (· ≤ ·) N) :
    ((⨆ i, N i : LieSubmodule R L M) : Set M) = ⋃ i, (N i : Set M) :=
  SetLike.coe_iSup_of_directed hN

/-- An element belongs to the supremum of a nonempty directed family of Lie submodules iff it
belongs to one of them. -/
theorem mem_iSup_of_directed [Nonempty ι] {N : ι → LieSubmodule R L M}
    (hN : Directed (· ≤ ·) N) {x : M} :
    x ∈ ⨆ i, N i ↔ ∃ i, x ∈ N i :=
  SetLike.mem_iSup_of_directed hN

/-- The underlying set of any indexed supremum of Lie submodules is the union of its finite
subfamily suprema. -/
theorem coe_iSup_eq_iUnion_finset_coe_biSup {ι : Type*} (N : ι → LieSubmodule R L M) :
    ((⨆ i, N i : LieSubmodule R L M) : Set M) =
      ⋃ t : Finset ι, ((⨆ i ∈ t, N i : LieSubmodule R L M) : Set M) :=
  SetLike.coe_iSup_eq_iUnion_finset_coe_biSup N

/-- An element belongs to an indexed supremum of Lie submodules iff it belongs to a finite
subfamily supremum. -/
theorem mem_iSup_iff_exists_finset {ι : Type*} (N : ι → LieSubmodule R L M) {x : M} :
    x ∈ ⨆ i, N i ↔ ∃ t : Finset ι, x ∈ ⨆ i ∈ t, N i :=
  SetLike.mem_iSup_iff_exists_finset N

/-- A Lie submodule is a compact element iff it is generated by a `Finset`. -/
theorem isCompactElement_iff_exists_finset {N : LieSubmodule R L M} :
    IsCompactElement N ↔ ∃ t : Finset M, lieSpan R L (t : Set M) = N :=
  SetLike.isCompactElement_iff_exists_finset (LieSubmodule.gi (R := R) (L := L) (M := M))

/-- An element lies in `LieSubmodule.lieSpan R L s` iff it lies in the Lie span of a `Finset` subset
of `s`. -/
theorem mem_lieSpan_iff_exists_finset {s : Set M} {x : M} :
    x ∈ lieSpan R L s ↔ ∃ t : Finset M, (t : Set M) ⊆ s ∧ x ∈ lieSpan R L (t : Set M) :=
  SetLike.mem_closure_iff_exists_finset (LieSubmodule.gi (R := R) (L := L) (M := M))

end LieSubmodule

/-! ### `LieSubalgebra` -/

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {ι : Sort*}

instance : SetLike.DirectedSupClosed (LieSubalgebra R L) L :=
  SetLike.DirectedSupClosed.of_exists_coe_eq_biUnion fun {S} hne hS ↦ by
    obtain ⟨A₀, hA₀⟩ := hne
    refine ⟨{ carrier := ⋃ A ∈ S, (A : Set L)
              add_mem' := fun hx hy ↦ ?_
              zero_mem' := Set.mem_biUnion hA₀ A₀.zero_mem
              smul_mem' := fun c _ hx ↦ ?_
              lie_mem' := fun hx hy ↦ ?_ }, rfl⟩
    · simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx hy ⊢
      obtain ⟨A₁, hA₁, hx₁⟩ := hx
      obtain ⟨A₂, hA₂, hy₂⟩ := hy
      obtain ⟨K, hK, h₁, h₂⟩ := hS A₁ hA₁ A₂ hA₂
      exact ⟨K, hK, K.add_mem (h₁ hx₁) (h₂ hy₂)⟩
    · simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx ⊢
      obtain ⟨A, hA, hxA⟩ := hx
      exact ⟨A, hA, A.smul_mem c hxA⟩
    · simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx hy ⊢
      obtain ⟨A₁, hA₁, hx₁⟩ := hx
      obtain ⟨A₂, hA₂, hy₂⟩ := hy
      obtain ⟨K, hK, h₁, h₂⟩ := hS A₁ hA₁ A₂ hA₂
      exact ⟨K, hK, K.lie_mem (h₁ hx₁) (h₂ hy₂)⟩

instance : IsCompactlyGenerated (LieSubalgebra R L) :=
  SetLike.isCompactlyGenerated_of_galoisInsertion (LieSubalgebra.gi (R := R) (L := L))

/-- The underlying set of the supremum of a nonempty directed set of Lie subalgebras is their
union. -/
theorem coe_sSup_of_directedOn {S : Set (LieSubalgebra R L)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) :
    (↑(sSup S) : Set L) = ⋃ A ∈ S, (A : Set L) :=
  SetLike.coe_sSup_of_directedOn hne hS

/-- An element belongs to the supremum of a nonempty directed set of Lie subalgebras iff it belongs
to one of them. -/
theorem mem_sSup_of_directedOn {S : Set (LieSubalgebra R L)} (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x : L} :
    x ∈ sSup S ↔ ∃ A ∈ S, x ∈ A :=
  SetLike.mem_sSup_of_directedOn hne hS

/-- The underlying set of the supremum of a nonempty directed family of Lie subalgebras is their
union. -/
theorem coe_iSup_of_directed [Nonempty ι] {A : ι → LieSubalgebra R L}
    (hA : Directed (· ≤ ·) A) :
    ((⨆ i, A i : LieSubalgebra R L) : Set L) = ⋃ i, (A i : Set L) :=
  SetLike.coe_iSup_of_directed hA

/-- An element belongs to the supremum of a nonempty directed family of Lie subalgebras iff it
belongs to one of them. -/
theorem mem_iSup_of_directed [Nonempty ι] {A : ι → LieSubalgebra R L}
    (hA : Directed (· ≤ ·) A) {x : L} :
    x ∈ ⨆ i, A i ↔ ∃ i, x ∈ A i :=
  SetLike.mem_iSup_of_directed hA

/-- The underlying set of any indexed supremum of Lie subalgebras is the union of its finite
subfamily suprema. -/
theorem coe_iSup_eq_iUnion_finset_coe_biSup {ι : Type*} (A : ι → LieSubalgebra R L) :
    ((⨆ i, A i : LieSubalgebra R L) : Set L) =
      ⋃ t : Finset ι, ((⨆ i ∈ t, A i : LieSubalgebra R L) : Set L) :=
  SetLike.coe_iSup_eq_iUnion_finset_coe_biSup A

/-- An element belongs to an indexed supremum of Lie subalgebras iff it belongs to a finite
subfamily supremum. -/
theorem mem_iSup_iff_exists_finset {ι : Type*} (A : ι → LieSubalgebra R L) {x : L} :
    x ∈ ⨆ i, A i ↔ ∃ t : Finset ι, x ∈ ⨆ i ∈ t, A i :=
  SetLike.mem_iSup_iff_exists_finset A

/-- A Lie subalgebra is a compact element iff it is generated by a `Finset`. -/
theorem isCompactElement_iff_exists_finset {A : LieSubalgebra R L} :
    IsCompactElement A ↔ ∃ t : Finset L, lieSpan R L (t : Set L) = A :=
  SetLike.isCompactElement_iff_exists_finset (LieSubalgebra.gi (R := R) (L := L))

/-- An element lies in `LieSubalgebra.lieSpan R L s` iff it lies in the Lie span of a `Finset`
subset of `s`. -/
theorem mem_lieSpan_iff_exists_finset {s : Set L} {x : L} :
    x ∈ lieSpan R L s ↔ ∃ t : Finset L, (t : Set L) ⊆ s ∧ x ∈ lieSpan R L (t : Set L) :=
  SetLike.mem_closure_iff_exists_finset (LieSubalgebra.gi (R := R) (L := L))

end LieSubalgebra
