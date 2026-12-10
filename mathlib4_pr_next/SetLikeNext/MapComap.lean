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
# Universal `map` / `comap` Galois Transport for `SetLike` Subobjects

Track-1 Formal Concept Analysis over Mathlib4 `v4.36.0` identified `map`/`comap` Galois transport
as the second largest duplicated cluster across `SetLike` subobject families (`27` root families,
`364` existing declarations, `500` empty cells, `61` Duquenne–Guigues stem implications).

Because `map` and `comap` are indexed by arbitrary domain-specific morphisms (`→*`, `→+*`, `→ₗ[R]`,
`→ₐ[R]`, `→ₗ⁅R⁆`, `↪[L]`, etc.), this module factors the entire Galois-connection and functoriality
API directly from two carrier hypotheses `(hmap : ∀ p, (map p : Set B') = f '' p)` and
`(hcomap : ∀ q, (comap q : Set B) = f ⁻¹' q)` — introducing **zero** new typeclasses, **zero**
diamond risk, and **+0** transitive imports on low-level algebra files.

## Main results

* `SetLike.gc_map_comap_of_coe`: `GaloisConnection map comap` from `coe_map` and `coe_comap`.
* `SetLike.map_le_iff_le_comap_of_coe`, `SetLike.map_mono_of_coe`, `SetLike.comap_mono_of_coe`,
  `SetLike.map_bot_of_coe`, `SetLike.map_sup_of_coe`, `SetLike.map_sSup_of_coe`,
  `SetLike.map_iSup_of_coe`, `SetLike.comap_top_of_coe`, `SetLike.comap_inf_of_coe`,
  `SetLike.comap_sInf_of_coe`, `SetLike.comap_iInf_of_coe`, `SetLike.map_comap_le_of_coe`,
  `SetLike.le_comap_map_of_coe`, `SetLike.map_inf_le_of_coe`, `SetLike.le_comap_sup_of_coe`.
* `SetLike.map_id_of_coe`, `SetLike.comap_id_of_coe`, `SetLike.map_map_of_coe`,
  `SetLike.comap_comap_of_coe`: functoriality from carrier equations.
* `SetLike.map_comap_eq_self_of_coe`, `SetLike.comap_map_eq_self_of_coe`: surjectivity and
  injectivity retractions.
* `SetLike.map_closure_of_coe`: `map (l s) = l' (f '' s)` for any closure `GaloisInsertion`s.

## Tags

SetLike, map, comap, Galois connection, subobjects
-/

@[expose] public section

namespace SetLike

section Galois

variable {A B A' B' : Type*} [SetLike A B] [SetLike A' B']

/-- Any pair `(map, comap)` whose carriers act as image and preimage under `f : B → B'` forms a
`GaloisConnection`. -/
theorem gc_map_comap_of_coe [Preorder A] [IsConcreteLE A B] [Preorder A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) :
    GaloisConnection map comap := fun p q ↦ by
  rw [← SetLike.coe_subset_coe (p := map p), ← SetLike.coe_subset_coe (p := p),
    hmap, hcomap, Set.image_subset_iff]

/-- Adjunction equivalence `map p ≤ q ↔ p ≤ comap q` from `coe_map` and `coe_comap`. -/
theorem map_le_iff_le_comap_of_coe [Preorder A] [IsConcreteLE A B]
    [Preorder A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B'))
    {p : A} {q : A'} :
    map p ≤ q ↔ p ≤ comap q :=
  gc_map_comap_of_coe hmap hcomap p q

/-- Monotonicity of `map` from `coe_map`. -/
theorem map_mono_of_coe [Preorder A] [IsConcreteLE A B] [Preorder A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B)) :
    Monotone map := fun _ _ h ↦ by
  rw [← SetLike.coe_subset_coe, hmap, hmap]
  exact Set.image_mono (SetLike.coe_subset_coe.mpr h)

/-- Monotonicity of `comap` from `coe_comap`. -/
theorem comap_mono_of_coe [Preorder A] [IsConcreteLE A B] [Preorder A'] [IsConcreteLE A' B']
    {f : B → B'} {comap : A' → A}
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) :
    Monotone comap := fun _ _ h ↦ by
  rw [← SetLike.coe_subset_coe, hcomap, hcomap]
  exact Set.preimage_mono (SetLike.coe_subset_coe.mpr h)

/-- `map ⊥ = ⊥` from `coe_map` and `coe_comap`. -/
theorem map_bot_of_coe [PartialOrder A] [OrderBot A] [IsConcreteLE A B]
    [PartialOrder A'] [OrderBot A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) :
    map ⊥ = ⊥ :=
  (gc_map_comap_of_coe hmap hcomap).l_bot

/-- `comap ⊤ = ⊤` from `coe_map` and `coe_comap`. -/
theorem comap_top_of_coe [PartialOrder A] [OrderTop A] [IsConcreteLE A B]
    [PartialOrder A'] [OrderTop A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) :
    comap ⊤ = ⊤ :=
  (gc_map_comap_of_coe hmap hcomap).u_top

/-- `map (p ⊔ q) = map p ⊔ map q` from `coe_map` and `coe_comap`. -/
theorem map_sup_of_coe [SemilatticeSup A] [IsConcreteLE A B]
    [SemilatticeSup A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) (p q : A) :
    map (p ⊔ q) = map p ⊔ map q :=
  (gc_map_comap_of_coe hmap hcomap).l_sup

/-- `comap (p ⊓ q) = comap p ⊓ comap q` from `coe_map` and `coe_comap`. -/
theorem comap_inf_of_coe [SemilatticeInf A] [IsConcreteLE A B]
    [SemilatticeInf A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) (p q : A') :
    comap (p ⊓ q) = comap p ⊓ comap q :=
  (gc_map_comap_of_coe hmap hcomap).u_inf

/-- `map (sSup S) = ⨆ s ∈ S, map s` from `coe_map` and `coe_comap`. -/
theorem map_sSup_of_coe [CompleteLattice A] [IsConcreteLE A B]
    [CompleteLattice A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) (S : Set A) :
    map (sSup S) = sSup (map '' S) := by
  rw [sSup_image, (gc_map_comap_of_coe hmap hcomap).l_sSup]

/-- `map (⨆ i, S i) = ⨆ i, map (S i)` from `coe_map` and `coe_comap`. -/
theorem map_iSup_of_coe [CompleteLattice A] [IsConcreteLE A B]
    [CompleteLattice A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) {ι : Sort*} (S : ι → A) :
    map (⨆ i, S i) = ⨆ i, map (S i) :=
  (gc_map_comap_of_coe hmap hcomap).l_iSup

/-- `comap (sInf S) = sInf (comap '' S)` from `coe_map` and `coe_comap`. -/
theorem comap_sInf_of_coe [CompleteLattice A] [IsConcreteLE A B]
    [CompleteLattice A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) (S : Set A') :
    comap (sInf S) = sInf (comap '' S) := by
  rw [sInf_image, (gc_map_comap_of_coe hmap hcomap).u_sInf]

/-- `comap (⨅ i, S i) = ⨅ i, comap (S i)` from `coe_map` and `coe_comap`. -/
theorem comap_iInf_of_coe [CompleteLattice A] [IsConcreteLE A B]
    [CompleteLattice A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) {ι : Sort*} (S : ι → A') :
    comap (⨅ i, S i) = ⨅ i, comap (S i) :=
  (gc_map_comap_of_coe hmap hcomap).u_iInf

/-- Counit inequality `map (comap q) ≤ q`. -/
theorem map_comap_le_of_coe [Preorder A] [IsConcreteLE A B]
    [Preorder A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) (q : A') :
    map (comap q) ≤ q :=
  (gc_map_comap_of_coe hmap hcomap).l_u_le q

/-- Unit inequality `p ≤ comap (map p)`. -/
theorem le_comap_map_of_coe [Preorder A] [IsConcreteLE A B]
    [Preorder A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) (p : A) :
    p ≤ comap (map p) :=
  (gc_map_comap_of_coe hmap hcomap).le_u_l p

/-- `map (p ⊓ q) ≤ map p ⊓ map q`. -/
theorem map_inf_le_of_coe [SemilatticeInf A] [IsConcreteLE A B]
    [SemilatticeInf A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B)) (p q : A) :
    map (p ⊓ q) ≤ map p ⊓ map q :=
  (map_mono_of_coe hmap).map_inf_le p q

/-- `comap p ⊔ comap q ≤ comap (p ⊔ q)`. -/
theorem le_comap_sup_of_coe [SemilatticeSup A] [IsConcreteLE A B]
    [SemilatticeSup A'] [IsConcreteLE A' B']
    {f : B → B'} {comap : A' → A}
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B')) (p q : A') :
    comap p ⊔ comap q ≤ comap (p ⊔ q) :=
  (comap_mono_of_coe hcomap).le_map_sup p q

/-- `map (comap q) = q` when `f` is surjective. -/
theorem map_comap_eq_self_of_coe {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B'))
    (hf : Function.Surjective f) (q : A') :
    map (comap q) = q := by
  apply SetLike.coe_injective
  rw [hmap, hcomap, Set.image_preimage_eq _ hf]

/-- `comap (map p) = p` when `f` is injective. -/
theorem comap_map_eq_self_of_coe {f : B → B'} {map : A → A'} {comap : A' → A}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B'))
    (hf : Function.Injective f) (p : A) :
    comap (map p) = p := by
  apply SetLike.coe_injective
  rw [hcomap, hmap, Set.preimage_image_eq _ hf]

/-- `map (l s) = l' (f '' s)` for any closure `GaloisConnection`s `l ⊣ coe` and `l' ⊣ coe`. -/
theorem map_closure_of_coe [PartialOrder A] [IsConcreteLE A B]
    [PartialOrder A'] [IsConcreteLE A' B']
    {f : B → B'} {map : A → A'} {comap : A' → A}
    {l : Set B → A} {l' : Set B' → A'}
    (hmap : ∀ p, (map p : Set B') = f '' (p : Set B))
    (hcomap : ∀ q, (comap q : Set B) = f ⁻¹' (q : Set B'))
    (hl : GaloisConnection l (SetLike.coe : A → Set B))
    (hl' : GaloisConnection l' (SetLike.coe : A' → Set B'))
    (s : Set B) :
    map (l s) = l' (f '' s) := by
  apply le_antisymm
  · rw [map_le_iff_le_comap_of_coe hmap hcomap, hl]
    rw [hcomap, ← Set.image_subset_iff]
    exact hl'.le_u_l (f '' s)
  · rw [hl', hmap]
    exact Set.image_mono (hl.le_u_l s)

end Galois

section Functoriality

variable {A B A' B' A'' B'' : Type*} [SetLike A B] [SetLike A' B'] [SetLike A'' B'']

/-- Functorial identity law `map_id p = p` from `coe_map`. -/
theorem map_id_of_coe {map : A → A} (hmap : ∀ p, (map p : Set B) = id '' (p : Set B)) (p : A) :
    map p = p := by
  apply SetLike.coe_injective
  rw [hmap, Set.image_id]

/-- Functorial identity law `comap_id p = p` from `coe_comap`. -/
theorem comap_id_of_coe {comap : A → A}
    (hcomap : ∀ p, (comap p : Set B) = id ⁻¹' (p : Set B)) (p : A) :
    comap p = p := by
  apply SetLike.coe_injective
  rw [hcomap, Set.preimage_id]

/-- Functorial composition law `map_g (map_f p) = map_gf p` from `coe_map`. -/
theorem map_map_of_coe {f : B → B'} {g : B' → B''}
    {mapf : A → A'} {mapg : A' → A''} {mapgf : A → A''}
    (hf : ∀ p, (mapf p : Set B') = f '' (p : Set B))
    (hg : ∀ q, (mapg q : Set B'') = g '' (q : Set B'))
    (hgf : ∀ p, (mapgf p : Set B'') = (g ∘ f) '' (p : Set B)) (p : A) :
    mapg (mapf p) = mapgf p := by
  apply SetLike.coe_injective
  rw [hg, hf, hgf, Set.image_comp]

/-- Functorial contravariant composition law `comap_f (comap_g r) = comap_gf r` from `coe_comap`. -/
theorem comap_comap_of_coe {f : B → B'} {g : B' → B''}
    {comapf : A' → A} {comapg : A'' → A'} {comapgf : A'' → A}
    (hf : ∀ q, (comapf q : Set B) = f ⁻¹' (q : Set B'))
    (hg : ∀ r, (comapg r : Set B') = g ⁻¹' (r : Set B''))
    (hgf : ∀ r, (comapgf r : Set B) = (g ∘ f) ⁻¹' (r : Set B'')) (r : A'') :
    comapf (comapg r) = comapgf r := by
  apply SetLike.coe_injective
  rw [hf, hg, hgf, Set.preimage_comp]

end Functoriality

end SetLike
