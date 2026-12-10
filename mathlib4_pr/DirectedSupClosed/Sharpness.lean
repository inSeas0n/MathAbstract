/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import DirectedSupClosed.CrossDomain
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Sets.Closeds

/-!
# Kernel-checked sharpness counterexamples for `SetLike.DirectedSupClosed`

This module proves that every hypothesis of `SetLike.DirectedSupClosed` and the Birkhoff–Frink
theorem (`SetLike.isCompactlyGenerated_of_galoisInsertion`) is sharp and non-vacuous:

1. `SetLike.not_directedSupClosed_closeds_real`: `TopologicalSpace.Closeds ℝ` admits a
   `GaloisInsertion` (`Closeds.gi`) with `SetLike.coe`, yet fails `SetLike.DirectedSupClosed`
   (witnessed by the ascending chain `n ↦ [1 / (n + 1), 1]`, whose union `(0, 1]` is not closed).
   Hence `DirectedSupClosed` cannot be dropped from Birkhoff–Frink.
2. `SetLike.opens_real_directedSupClosed_and_not_isCompactlyGenerated`: `TopologicalSpace.Opens ℝ`
   satisfies `SetLike.DirectedSupClosed` (and Scott continuity), yet is **not** compactly generated
   (`¬ IsCompactlyGenerated (Opens ℝ)`), because the only compact open subset of `ℝ` is `∅`.
   Hence the `GaloisInsertion` hypothesis cannot be dropped from Birkhoff–Frink.
3. `SetLike.not_directedSupClosed_upperSet_bool`: `UpperSet Bool` is a `SetLike` complete lattice
   ordered by reverse inclusion (`sSup = ⋂`), and fails `SetLike.DirectedSupClosed`.
-/

@[expose] public section

namespace SetLike

open TopologicalSpace

/-- `TopologicalSpace.Closeds ℝ` is NOT `DirectedSupClosed`: the ascending chain
`n ↦ [1 / (n + 1), 1]` has union `(0, 1]`, which is not closed in `ℝ`. -/
theorem not_directedSupClosed_closeds_real : ¬ DirectedSupClosed (Closeds ℝ) ℝ := by
  intro h
  let f : ℕ → Closeds ℝ := fun n ↦ ⟨Set.Icc (1 / ((n : ℝ) + 1)) 1, isClosed_Icc⟩
  have hf : Monotone f := by
    intro m n hmn x hx
    refine ⟨le_trans ?_ hx.1, hx.2⟩
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le hm hle
  have hUnion : (⋃ n : ℕ, (f n : Set ℝ)) = Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioc, f, Closeds.coe_mk]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_of_lt_of_le (by positivity) h1, h2⟩
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
      exact ⟨n, le_of_lt hn, hx1⟩
  have hClosed : IsClosed (Set.Ioc (0 : ℝ) 1) := by
    have hEq := coe_iSup_of_monotone hf
    rw [hUnion] at hEq
    rw [← hEq]
    exact (⨆ n, f n).isClosed
  have h0 : (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [← hClosed.closure_eq, closure_Ioc (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact Set.left_mem_Icc.mpr zero_le_one
  exact lt_irrefl (0 : ℝ) h0.1

/-- `Closeds ℝ` witnesses that admitting a `GaloisInsertion` `l ⊣ SetLike.coe` does NOT imply
`DirectedSupClosed`. -/
theorem exists_galoisInsertion_not_directedSupClosed :
    ∃ l : Set ℝ → Closeds ℝ,
      Nonempty (GaloisInsertion l (SetLike.coe : Closeds ℝ → Set ℝ)) ∧
        ¬ DirectedSupClosed (Closeds ℝ) ℝ :=
  ⟨Closeds.closure, ⟨Closeds.gi⟩, not_directedSupClosed_closeds_real⟩

/-- `TopologicalSpace.Opens ℝ` is `DirectedSupClosed` yet NOT `IsCompactlyGenerated`:
every compact open subset of `ℝ` is clopen and non-universal, hence empty, so `⊤` is not a
supremum of compact elements. This proves the `GaloisInsertion` hypothesis in
`SetLike.isCompactlyGenerated_of_galoisInsertion` is sharp. -/
theorem opens_real_directedSupClosed_and_not_isCompactlyGenerated :
    DirectedSupClosed (Opens ℝ) ℝ ∧ ¬ IsCompactlyGenerated (Opens ℝ) := by
  refine ⟨inferInstance, fun hcg ↦ ?_⟩
  obtain ⟨S, hcomp, hsup⟩ := hcg.exists_sSup_eq (⊤ : Opens ℝ)
  have hSub : ∀ U ∈ S, U = (⊥ : Opens ℝ) := by
    intro U hUS
    have hK : IsCompact (U : Set ℝ) := (Opens.isCompactElement_iff U).mp (hcomp U hUS)
    have hClopen : IsClopen (U : Set ℝ) := ⟨hK.isClosed, U.isOpen⟩
    rcases isClopen_iff.mp hClopen with hEmpty | hUniv
    · exact SetLike.coe_injective hEmpty
    · exfalso
      have hCompactUniv : IsCompact (Set.univ : Set ℝ) := hUniv ▸ hK
      exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp hCompactUniv)
  have hle : sSup S ≤ (⊥ : Opens ℝ) := sSup_le fun U hUS ↦ le_of_eq (hSub U hUS)
  rw [hsup] at hle
  have h0 : (0 : ℝ) ∈ (⊥ : Opens ℝ) := hle (show (0 : ℝ) ∈ (⊤ : Opens ℝ) from trivial)
  exact h0

/-- `UpperSet Bool` is a `SetLike` complete lattice (ordered by reverse inclusion) that fails
`DirectedSupClosed`: on the 2-element chain `{⊥, ⊤}`, `sSup {⊥, ⊤} = ⊤` has empty carrier while
the union of carriers is `Set.univ`. -/
theorem not_directedSupClosed_upperSet_bool : ¬ DirectedSupClosed (UpperSet Bool) Bool := by
  intro h
  let S : Set (UpperSet Bool) := {⊥, ⊤}
  have hne : S.Nonempty := ⟨⊥, by simp [S]⟩
  have hdir : DirectedOn (· ≤ ·) S := by
    intro a ha b hb
    exact ⟨⊤, by simp [S], le_top, le_top⟩
  have hEq := coe_sSup_of_directedOn hne hdir
  have hTop : sSup S = (⊤ : UpperSet Bool) :=
    le_antisymm le_top (le_sSup (by simp [S]))
  rw [hTop] at hEq
  have htrue : true ∈ (⋃ s ∈ S, (s : Set Bool)) := by
    refine Set.mem_biUnion (show (⊥ : UpperSet Bool) ∈ S by simp [S]) ?_
    trivial
  rw [← hEq] at htrue
  exact htrue

end SetLike
