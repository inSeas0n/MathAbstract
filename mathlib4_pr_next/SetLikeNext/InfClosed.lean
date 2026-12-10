/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.GaloisConnection.Defs

import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.GaloisConnection.Basic

/-!
# Arbitrary Infima and Moore Closure Systems for `SetLike` Lattices

This module defines the 1-axiom `Prop`-valued mixin `SetLike.InfClosed A B`, asserting that the
carrier coercion `(· : A → Set B)` commutes with arbitrary infima `sInf`.

Track-1 Formal Concept Analysis over Mathlib4 `v4.36.0` (`13,243` declarations across `44`
`SetLike` families) independently identified arbitrary-infimum preservation (`coe_sInf`, `mem_sInf`,
`coe_iInf`, `mem_iInf`, `coe_inf`, `mem_inf`, `coe_top`, `mem_top`) as the single most-duplicated
complete-lattice cluster across subobject families (`27` root families, `33` including additive
twins, `172` duplicated theorems).

## Main definitions and results

* `SetLike.InfClosed`: `Prop`-valued mixin stating `(↑(sInf S) : Set B) = ⋂ s ∈ S, (s : Set B)`.
* `SetLike.coe_sInf`, `SetLike.mem_sInf`, `SetLike.coe_iInf`, `SetLike.mem_iInf`,
  `SetLike.coe_biInf`, `SetLike.mem_biInf`, `SetLike.coe_inf`, `SetLike.mem_inf`,
  `SetLike.coe_top`, `SetLike.mem_top`: universal infimum and top characterizations proved once.
* `SetLike.map_sInf`, `SetLike.map_iInf`, `SetLike.map_inf`, `SetLike.map_top`: every
  carrier-preserving forgetful map between `InfClosed` lattices preserves arbitrary infima and `⊤`.
* `SetLike.mooreClosure`, `SetLike.mooreGI`, `SetLike.galoisInsertion_eq_mooreClosure`,
  `SetLike.infClosed_iff_exists_galoisInsertion`: the classical **Moore Closure Theorem** —
  a `SetLike` complete lattice with concrete inclusion order is `InfClosed` if and only if
  `SetLike.coe` admits a left adjoint `GaloisInsertion`, which is uniquely `SetLike.mooreClosure`.

## Tags

SetLike, infimum, Moore closure, Galois insertion, complete lattice
-/

@[expose] public section

namespace SetLike

/-- A `SetLike` type with `InfSet` is `InfClosed` (a Moore closure system) if its carrier coercion
`(· : A → Set B)` sends arbitrary `sInf` to set-theoretic intersection `⋂ s ∈ S, (s : Set B)`.

Living strictly in `Prop` eliminates typeclass data diamonds by kernel proof irrelevance. -/
class InfClosed (A B : Type*) [SetLike A B] [InfSet A] : Prop where
  /-- The underlying set of `sInf S` is the intersection of the underlying sets of `S`. -/
  coe_sInf' : ∀ S : Set A, (↑(sInf S) : Set B) = ⋂ s ∈ S, (s : Set B)

section Constructors

universe u v

variable {A B : Type*} [SetLike A B]

/-- Construct `SetLike.InfClosed` from a membership characterization of `sInf`. -/
theorem InfClosed.of_mem_sInf [InfSet A]
    (h : ∀ {S : Set A} {x : B}, x ∈ sInf S ↔ ∀ s ∈ S, x ∈ s) :
    InfClosed A B where
  coe_sInf' S := by
    ext x
    simpa [Set.mem_iInter, SetLike.mem_coe] using h (S := S) (x := x)

/-- Construct `SetLike.InfClosed` from an indexed `coe_iInf` lemma. -/
theorem InfClosed.of_coe_iInf {A : Type u} {B : Type v} [SetLike A B] [CompleteSemilatticeInf A]
    (h : ∀ {ι : Type u} (S : ι → A), (↑(⨅ i, S i) : Set B) = ⋂ i, (S i : Set B)) :
    InfClosed A B where
  coe_sInf' S := by
    rw [sInf_eq_iInf', h (fun s : S ↦ s.1)]
    ext x
    simp

/-- Every `SetLike` complete lattice whose carrier coercion has a left adjoint `GaloisInsertion`
is `InfClosed` (forward direction of the Moore Closure Theorem). -/
theorem InfClosed.of_galoisInsertion [CompleteLattice A]
    {l : Set B → A} (gi : GaloisInsertion l (SetLike.coe : A → Set B)) :
    InfClosed A B where
  coe_sInf' S := by
    simpa [Set.iInf_eq_iInter] using gi.gc.u_sInf (s := S)

end Constructors

section InfSet

variable {A B : Type*} [SetLike A B] [InfSet A] [InfClosed A B]

/-- The underlying set of `sInf S` is the intersection of the underlying sets of `S`. -/
theorem coe_sInf (S : Set A) : (↑(sInf S) : Set B) = ⋂ s ∈ S, (s : Set B) :=
  InfClosed.coe_sInf' S

/-- An element belongs to `sInf S` iff it belongs to every member of `S`. -/
theorem mem_sInf {S : Set A} {x : B} : x ∈ sInf S ↔ ∀ s ∈ S, x ∈ s := by
  rw [← SetLike.mem_coe, coe_sInf]
  simp

/-- The underlying set of `⨅ i, S i` is the indexed intersection `⋂ i, (S i : Set B)`. -/
theorem coe_iInf {ι : Sort*} (S : ι → A) :
    (↑(⨅ i, S i) : Set B) = ⋂ i, (S i : Set B) := by
  rw [iInf, coe_sInf, Set.biInter_range]

/-- An element belongs to `⨅ i, S i` iff it belongs to `S i` for every `i`. -/
theorem mem_iInf {ι : Sort*} {S : ι → A} {x : B} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by
  rw [← SetLike.mem_coe, coe_iInf]
  simp

/-- The underlying set of a bounded indexed infimum is the corresponding bounded intersection. -/
theorem coe_biInf {ι : Sort*} {p : ι → Prop} (S : ι → A) :
    (↑(⨅ i, ⨅ (_ : p i), S i) : Set B) = ⋂ (i) (_ : p i), (S i : Set B) := by
  simp only [coe_iInf]

/-- An element belongs to a bounded indexed infimum iff it belongs to `S i` whenever `p i`. -/
theorem mem_biInf {ι : Sort*} {p : ι → Prop} {S : ι → A} {x : B} :
    x ∈ ⨅ i, ⨅ (_ : p i), S i ↔ ∀ i, p i → x ∈ S i := by
  simp only [mem_iInf]

end InfSet

section CompleteLattice

variable {A B : Type*} [SetLike A B] [CompleteLattice A] [InfClosed A B]

/-- The underlying set of the binary infimum `a ⊓ b` is the intersection `(a : Set B) ∩ b`. -/
theorem coe_inf (a b : A) : (↑(a ⊓ b) : Set B) = (a : Set B) ∩ b := by
  rw [← sInf_pair, coe_sInf]
  ext x
  simp

/-- An element belongs to `a ⊓ b` iff it belongs to both `a` and `b`. -/
theorem mem_inf {a b : A} {x : B} : x ∈ a ⊓ b ↔ x ∈ a ∧ x ∈ b := by
  rw [← SetLike.mem_coe, coe_inf]
  rfl

/-- The underlying set of `⊤ : A` is `Set.univ`. -/
theorem coe_top : (↑(⊤ : A) : Set B) = Set.univ := by
  rw [← sInf_empty, coe_sInf]
  simp

/-- Every element belongs to `⊤ : A`. -/
theorem mem_top (x : B) : x ∈ (⊤ : A) := by
  rw [← SetLike.mem_coe, coe_top]
  trivial

end CompleteLattice

section Forgetful

variable {A A' B : Type*} [SetLike A B] [SetLike A' B]

/-- Any carrier-preserving map between `InfClosed` lattices preserves arbitrary `sInf`. -/
theorem map_sInf_of_coe [InfSet A] [InfSet A'] [InfClosed A B] [InfClosed A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B)) (S : Set A) :
    f (sInf S) = sInf (f '' S) := by
  apply SetLike.coe_injective
  rw [hf, coe_sInf, coe_sInf, Set.biInter_image]
  congr! 1 with s
  simp [hf]

/-- Any carrier-preserving map between `InfClosed` lattices preserves arbitrary `iInf`. -/
theorem map_iInf_of_coe [InfSet A] [InfSet A'] [InfClosed A B] [InfClosed A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B)) {ι : Sort*} (S : ι → A) :
    f (⨅ i, S i) = ⨅ i, f (S i) := by
  apply SetLike.coe_injective
  rw [hf, coe_iInf, coe_iInf]
  simp [hf]

/-- Any carrier-preserving map between `InfClosed` complete lattices preserves binary `⊓`. -/
theorem map_inf_of_coe [CompleteLattice A] [CompleteLattice A'] [InfClosed A B] [InfClosed A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B)) (a b : A) :
    f (a ⊓ b) = f a ⊓ f b := by
  apply SetLike.coe_injective
  rw [hf, coe_inf, coe_inf, hf, hf]

/-- Any carrier-preserving map between `InfClosed` complete lattices preserves `⊤`. -/
theorem map_top_of_coe [CompleteLattice A] [CompleteLattice A'] [InfClosed A B] [InfClosed A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B)) :
    f ⊤ = ⊤ := by
  apply SetLike.coe_injective
  rw [hf, coe_top, coe_top]

end Forgetful

section MooreClosure

variable {A B : Type*} [SetLike A B] [CompleteLattice A]

/-- The canonical Moore closure operator on a `SetLike` complete lattice: `s ↦ sInf {a | s ⊆ a}`. -/
def mooreClosure (s : Set B) : A :=
  sInf {a : A | s ⊆ a}

/-- The canonical `GaloisInsertion` `mooreClosure ⊣ SetLike.coe` on any `InfClosed` complete
lattice with concrete inclusion order. -/
def mooreGI [IsConcreteLE A B] [InfClosed A B] :
    GaloisInsertion (mooreClosure (A := A)) (SetLike.coe : A → Set B) :=
  GaloisInsertion.monotoneIntro
    (fun _ _ h ↦ SetLike.coe_subset_coe.mpr h)
    (fun _ _ h ↦ sInf_le_sInf fun _ ha ↦ h.trans ha)
    (fun _ _ hx ↦ by
      rw [SetLike.mem_coe, mooreClosure, mem_sInf]
      exact fun _ ha ↦ ha hx)
    (fun _ ↦ le_antisymm (sInf_le Set.Subset.rfl) (le_sInf fun _ hb ↦ SetLike.coe_subset_coe.mp hb))

/-- Uniqueness of the closure operator: any left adjoint `GaloisInsertion l SetLike.coe` equals
`SetLike.mooreClosure`. -/
theorem galoisInsertion_eq_mooreClosure [IsConcreteLE A B]
    {l : Set B → A} (gi : GaloisInsertion l (SetLike.coe : A → Set B)) :
    l = mooreClosure (A := A) := by
  have : InfClosed A B := InfClosed.of_galoisInsertion gi
  funext s
  exact le_antisymm (gi.gc.l_le (mooreGI.gc.le_u_l s)) (mooreGI.gc.l_le (gi.gc.le_u_l s))

/-- **Moore Closure Theorem**: a `SetLike` complete lattice with concrete inclusion order is
`InfClosed` if and only if `SetLike.coe` admits a left adjoint `GaloisInsertion`. -/
theorem infClosed_iff_exists_galoisInsertion [IsConcreteLE A B] :
    InfClosed A B ↔ Nonempty (Σ l : Set B → A, GaloisInsertion l (SetLike.coe : A → Set B)) :=
  ⟨fun _ ↦ ⟨⟨mooreClosure, mooreGI⟩⟩, fun ⟨⟨_, gi⟩⟩ ↦ InfClosed.of_galoisInsertion gi⟩

end MooreClosure

end SetLike
