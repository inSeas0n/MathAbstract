/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import DirectedSupClosed
public import Mathlib.Order.ScottContinuity

import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.CompleteLattice.Basic

/-!
# Equivalence Between `SetLike.DirectedSupClosed` and Scott Continuity

This module connects the `Prop`-valued mixin `SetLike.DirectedSupClosed` to Mathlib's
`ScottContinuous` API (`Mathlib.Order.ScottContinuity`).

## Main results

* `SetLike.directedSupClosed_iff_scottContinuous`: for a `SetLike` complete semilattice with
  concrete inclusion order, `SetLike.DirectedSupClosed A B` holds if and only if the carrier
  coercion `(SetLike.coe : A → Set B)` is `ScottContinuous`.
* `SetLike.scottContinuous_coe`: `@[fun_prop]` lemma stating that `SetLike.coe` is
  `ScottContinuous` whenever `[SetLike.DirectedSupClosed A B]` holds.
* `SetLike.scottContinuous_of_coe_eq`: every carrier-preserving map between `DirectedSupClosed`
  lattices is `ScottContinuous`.

## Tags

SetLike, directed supremum, Scott continuity
-/

@[expose] public section

namespace SetLike

variable {A B : Type*} [SetLike A B] [CompleteSemilatticeSup A]

/-- A `SetLike` complete semilattice is `DirectedSupClosed` if and only if its carrier coercion
`(· : A → Set B)` is `ScottContinuous`. -/
theorem directedSupClosed_iff_scottContinuous :
    DirectedSupClosed A B ↔ ScottContinuous (SetLike.coe : A → Set B) := by
  constructor
  · intro h d hdne hdir a ha
    rw [isLUB_iff_sSup_eq] at ha
    rw [← ha, isLUB_iff_sSup_eq, coe_sSup_of_directedOn hdne hdir, Set.sSup_eq_sUnion,
      Set.sUnion_image]
  · intro h
    refine ⟨fun {S} hne hdir ↦ ?_⟩
    have hLUB := h hne hdir (isLUB_sSup S)
    rw [isLUB_iff_sSup_eq, Set.sSup_eq_sUnion, Set.sUnion_image] at hLUB
    exact hLUB.symm

/-- The carrier coercion of a `DirectedSupClosed` lattice is `ScottContinuous`. -/
@[fun_prop]
theorem scottContinuous_coe [DirectedSupClosed A B] :
    ScottContinuous (SetLike.coe : A → Set B) :=
  directedSupClosed_iff_scottContinuous.mp inferInstance

/-- Any carrier-preserving forgetful map between `DirectedSupClosed` complete semilattices is
`ScottContinuous`. -/
theorem scottContinuous_of_coe_eq {A' : Type*} [SetLike A' B] [CompleteSemilatticeSup A']
    [IsConcreteLE A B] [IsConcreteLE A' B] [DirectedSupClosed A B] [DirectedSupClosed A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B)) :
    ScottContinuous f := by
  intro d hdne hdir a ha
  rw [isLUB_iff_sSup_eq] at ha ⊢
  rw [← ha]
  exact (map_sSup_of_directedOn f hf hdne hdir).symm

end SetLike
