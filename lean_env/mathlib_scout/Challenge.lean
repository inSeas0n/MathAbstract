import Generated.DirectedSupClosed

/-!
# Palomar Verification Challenge — MathAbstract (`SetLike.DirectedSupClosed`)

Minimal-import Palomar challenge specification for `Generated.DirectedSupClosed`
(Mathlib4 `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

This file restates 26 curated headline theorems from `Generated.DirectedSupClosed`
with their full un-abbreviated types across:
1. All 10 universal `SetLike.DirectedSupClosed` constructors and factored theorems;
2. 6 verified 1-line forwarding replacements (`MathAbstract.Forwarding`) covering
   `Subsemigroup`, `Submonoid`, `Subgroup`, `Subsemiring`, `Subring`, and `Submodule`;
3. 10 autonomously synthesized missing Mathlib4 theorems (`MathAbstract.Transferred`)
   covering `FirstOrder.Language.Substructure`, `IntermediateField`,
   `NonUnitalStarSubalgebra`, `NonUnitalSubalgebra`, `NonUnitalSubring`,
   `NonUnitalSubsemiring`, `Subalgebra`, and `Subfield`.

Every `#guard_msgs` block pins the exact axiom footprint strictly within
`{propext, Classical.choice, Quot.sound}` — ZERO `sorryAx`, ZERO `native_decide`,
ZERO custom axioms.
-/

namespace MathAbstract.Challenge

universe u v

-- =============================================================================
-- 1. Diamond-free Prop-valued mixin definitional coherence check
-- =============================================================================

example {G : Type*} [Group G] :
    (inferInstance : SetLike.DirectedSupClosed (Subgroup G) G) =
      instDirectedSupClosed_Subgroup := rfl

-- =============================================================================
-- 2. Universal `SetLike.DirectedSupClosed` constructors & factored theorems (10)
-- =============================================================================

example {A : Type u} {B : Type v} [SetLike A B] [CompleteLattice A]
    (h : ∀ {ι : Type u} [Nonempty ι] {S : ι → A}, Directed (· ≤ ·) S →
      ((⨆ i, S i : A) : Set B) = ⋃ i, (S i : Set B)) :
    SetLike.DirectedSupClosed A B :=
  SetLike.DirectedSupClosed.of_coe_iSup h

example {A : Type u} {B : Type v} [SetLike A B] [CompleteLattice A]
    (h : ∀ {S : Set A}, S.Nonempty → DirectedOn (· ≤ ·) S →
      ∀ {x : B}, x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s) :
    SetLike.DirectedSupClosed A B :=
  SetLike.DirectedSupClosed.of_mem_sSup h

example {A B : Type*} [SetLike A B] [CompleteLattice A] [SetLike.DirectedSupClosed A B]
    {S : Set A} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S) :
    ((sSup S : A) : Set B) = ⋃ s ∈ S, (s : Set B) :=
  SetLike.DirectedSupClosed.coe_sSup_of_directedOn hSne hS

example {A B : Type*} [SetLike A B] [CompleteLattice A] [SetLike.DirectedSupClosed A B]
    {S : Set A} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S) {x : B} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  SetLike.DirectedSupClosed.mem_sSup_of_directedOn hSne hS

example {A B : Type*} [SetLike A B] [CompleteLattice A] [SetLike.DirectedSupClosed A B]
    {ι : Sort*} [Nonempty ι] {S : ι → A} (hS : Directed (· ≤ ·) S) :
    ((⨆ i, S i : A) : Set B) = ⋃ i, (S i : Set B) :=
  SetLike.DirectedSupClosed.coe_iSup_of_directed hS

example {A B : Type*} [SetLike A B] [CompleteLattice A] [SetLike.DirectedSupClosed A B]
    {ι : Sort*} [Nonempty ι] {S : ι → A} (hS : Directed (· ≤ ·) S) {x : B} :
    x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i :=
  SetLike.DirectedSupClosed.mem_iSup_of_directed hS

example {A B : Type*} [SetLike A B] [CompleteLattice A] [SetLike.DirectedSupClosed A B]
    (a : ℕ →o A) :
    ((⨆ k, a k : A) : Set B) = ⋃ k, (a k : Set B) :=
  SetLike.DirectedSupClosed.coe_iSup_of_chain a

example {A B : Type*} [SetLike A B] [CompleteLattice A] [SetLike.DirectedSupClosed A B]
    (a : ℕ →o A) (x : B) :
    x ∈ ⨆ k, a k ↔ ∃ k, x ∈ a k :=
  SetLike.DirectedSupClosed.mem_iSup_of_chain a x

example {A B : Type*} [SetLike A B] [CompleteLattice A] [SetLike.DirectedSupClosed A B]
    {ι : Type*} (S : ι → A) :
    ((⨆ i, S i : A) : Set B) = ⋃ s : Finset ι, ((⨆ i ∈ s, S i : A) : Set B) :=
  SetLike.DirectedSupClosed.coe_iSup_eq_iUnion_finset_coe_biSup S

example {A B : Type*} [Mul B] [SetLike A B] [CompleteLattice A]
    [IsConcreteLE A B] [MulMemClass A B] [SetLike.DirectedSupClosed A B]
    {ι : Sort*} [Nonempty ι] {S : ι → A} [∀ i, IsMulCommutative (S i)]
    (dir : Directed (· ≤ ·) S) :
    IsMulCommutative (⨆ i, S i : A) :=
  SetLike.DirectedSupClosed.isMulCommutative_iSup dir

-- =============================================================================
-- 3. Verified 1-line forwarding replacements across algebraic families (6)
-- =============================================================================

example {M : Type*} [Mul M] {ι : Sort*} [Nonempty ι] {S : ι → Subsemigroup M}
    (hS : Directed (· ≤ ·) S) :
    ((⨆ i, S i : Subsemigroup M) : Set M) = ⋃ i, (S i : Set M) :=
  MathAbstract.Forwarding.Subsemigroup_coe_iSup_of_directed_fwd hS

example {M : Type*} [MulOneClass M] {ι : Sort*} [Nonempty ι] {S : ι → Submonoid M}
    [∀ i, IsMulCommutative (S i)] (dir : Directed (· ≤ ·) S) :
    IsMulCommutative (⨆ i, S i : Submonoid M) :=
  MathAbstract.Forwarding.Submonoid_isMulCommutative_iSup_fwd dir

example {G : Type*} [Group G] {ι : Type*} (S : ι → Subgroup G) :
    ((⨆ i, S i : Subgroup G) : Set G) = ⋃ s : Finset ι, ((⨆ i ∈ s, S i : Subgroup G) : Set G) :=
  MathAbstract.Forwarding.Subgroup_coe_iSup_eq_iUnion_finset_coe_biSup_fwd S

example {R : Type*} [Semiring R] {S : Set (Subsemiring R)}
    (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S) :
    ((sSup S : Subsemiring R) : Set R) = ⋃ s ∈ S, (s : Set R) :=
  MathAbstract.Forwarding.Subsemiring_coe_sSup_of_directedOn_fwd hSne hS

example {R : Type*} [Ring R] {ι : Sort*} [Nonempty ι] {S : ι → Subring R}
    [∀ i, IsMulCommutative (S i)] (dir : Directed (· ≤ ·) S) :
    IsMulCommutative (⨆ i, S i : Subring R) :=
  MathAbstract.Forwarding.Subring_isMulCommutative_iSup_fwd dir

example {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (a : ℕ →o Submodule R M) :
    ((⨆ k, a k : Submodule R M) : Set M) = ⋃ k, (a k : Set M) :=
  MathAbstract.Forwarding.Submodule_coe_iSup_of_chain_fwd a

-- =============================================================================
-- 4. Autonomously synthesized missing Mathlib4 theorems (`T_new`) (10)
-- =============================================================================

example {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {ι : Sort*} [Nonempty ι] {S : ι → L.Substructure M} (hS : Directed (· ≤ ·) S) :
    ((⨆ i, S i : L.Substructure M) : Set M) = ⋃ i, (S i : Set M) :=
  MathAbstract.Transferred.FirstOrder_Substructure_coe_iSup_of_directed hS

example {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {ι : Type*} (S : ι → L.Substructure M) :
    ((⨆ i, S i : L.Substructure M) : Set M) =
      ⋃ s : Finset ι, ((⨆ i ∈ s, S i : L.Substructure M) : Set M) :=
  MathAbstract.Transferred.FirstOrder_Substructure_coe_iSup_eq_iUnion_finset_coe_biSup S

example {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Sort*} [Nonempty ι] {S : ι → IntermediateField K L}
    (hS : Directed (· ≤ ·) S) {x : L} :
    x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i :=
  MathAbstract.Transferred.IntermediateField_mem_iSup_of_directed hS

example {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Sort*} [Nonempty ι] {S : ι → IntermediateField K L}
    [∀ i, IsMulCommutative (S i)] (dir : Directed (· ≤ ·) S) :
    IsMulCommutative (⨆ i, S i : IntermediateField K L) :=
  MathAbstract.Transferred.IntermediateField_isMulCommutative_iSup dir

example {R A : Type*} [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (a : ℕ →o NonUnitalStarSubalgebra R A) :
    ((⨆ k, a k : NonUnitalStarSubalgebra R A) : Set A) = ⋃ k, (a k : Set A) :=
  MathAbstract.Transferred.NonUnitalStarSubalgebra_coe_iSup_of_chain a

example {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {S : Set (NonUnitalSubalgebra R A)} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S) {x : A} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  MathAbstract.Transferred.NonUnitalSubalgebra_mem_sSup_of_directedOn hSne hS

example {R : Type*} [NonUnitalNonAssocRing R] (a : ℕ →o NonUnitalSubring R) :
    ((⨆ k, a k : NonUnitalSubring R) : Set R) = ⋃ k, (a k : Set R) :=
  MathAbstract.Transferred.NonUnitalSubring_coe_iSup_of_chain a

example {R : Type*} [NonUnitalNonAssocSemiring R] (a : ℕ →o NonUnitalSubsemiring R) (x : R) :
    x ∈ ⨆ k, a k ↔ ∃ k, x ∈ a k :=
  MathAbstract.Transferred.NonUnitalSubsemiring_mem_iSup_of_chain a x

example {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : ℕ →o Subalgebra R A) (x : A) :
    x ∈ ⨆ k, a k ↔ ∃ k, x ∈ a k :=
  MathAbstract.Transferred.Subalgebra_mem_iSup_of_chain a x

example {K : Type*} [DivisionRing K] {ι : Sort*} [Nonempty ι] {S : ι → Subfield K}
    [∀ i, IsMulCommutative (S i)] (dir : Directed (· ≤ ·) S) :
    IsMulCommutative (⨆ i, S i : Subfield K) :=
  MathAbstract.Transferred.Subfield_isMulCommutative_iSup dir

-- =============================================================================
-- 5. Strict exact axiom pinning (`<= {propext, Classical.choice, Quot.sound}`)
-- =============================================================================

/-- info: 'SetLike.DirectedSupClosed.of_coe_iSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.of_coe_iSup

/-- info: 'SetLike.DirectedSupClosed.of_mem_sSup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.of_mem_sSup

/-- info: 'SetLike.DirectedSupClosed.coe_sSup_of_directedOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.coe_sSup_of_directedOn

/-- info: 'SetLike.DirectedSupClosed.mem_sSup_of_directedOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.mem_sSup_of_directedOn

/-- info: 'SetLike.DirectedSupClosed.coe_iSup_of_directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.coe_iSup_of_directed

/-- info: 'SetLike.DirectedSupClosed.mem_iSup_of_directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.mem_iSup_of_directed

/-- info: 'SetLike.DirectedSupClosed.coe_iSup_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.coe_iSup_of_chain

/-- info: 'SetLike.DirectedSupClosed.mem_iSup_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.mem_iSup_of_chain

/-- info: 'SetLike.DirectedSupClosed.coe_iSup_eq_iUnion_finset_coe_biSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.coe_iSup_eq_iUnion_finset_coe_biSup

/-- info: 'SetLike.DirectedSupClosed.isMulCommutative_iSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SetLike.DirectedSupClosed.isMulCommutative_iSup

/-- info: 'MathAbstract.Forwarding.Subsemigroup_coe_iSup_of_directed_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Forwarding.Subsemigroup_coe_iSup_of_directed_fwd

/-- info: 'MathAbstract.Forwarding.Submonoid_isMulCommutative_iSup_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Forwarding.Submonoid_isMulCommutative_iSup_fwd

/-- info: 'MathAbstract.Forwarding.Subgroup_coe_iSup_eq_iUnion_finset_coe_biSup_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Forwarding.Subgroup_coe_iSup_eq_iUnion_finset_coe_biSup_fwd

/-- info: 'MathAbstract.Forwarding.Subsemiring_coe_sSup_of_directedOn_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Forwarding.Subsemiring_coe_sSup_of_directedOn_fwd

/-- info: 'MathAbstract.Forwarding.Subring_isMulCommutative_iSup_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Forwarding.Subring_isMulCommutative_iSup_fwd

/-- info: 'MathAbstract.Forwarding.Submodule_coe_iSup_of_chain_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Forwarding.Submodule_coe_iSup_of_chain_fwd

/-- info: 'MathAbstract.Transferred.FirstOrder_Substructure_coe_iSup_of_directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.FirstOrder_Substructure_coe_iSup_of_directed

/-- info: 'MathAbstract.Transferred.FirstOrder_Substructure_coe_iSup_eq_iUnion_finset_coe_biSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.FirstOrder_Substructure_coe_iSup_eq_iUnion_finset_coe_biSup

/-- info: 'MathAbstract.Transferred.IntermediateField_mem_iSup_of_directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.IntermediateField_mem_iSup_of_directed

/-- info: 'MathAbstract.Transferred.IntermediateField_isMulCommutative_iSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.IntermediateField_isMulCommutative_iSup

/-- info: 'MathAbstract.Transferred.NonUnitalStarSubalgebra_coe_iSup_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.NonUnitalStarSubalgebra_coe_iSup_of_chain

/-- info: 'MathAbstract.Transferred.NonUnitalSubalgebra_mem_sSup_of_directedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.NonUnitalSubalgebra_mem_sSup_of_directedOn

/-- info: 'MathAbstract.Transferred.NonUnitalSubring_coe_iSup_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.NonUnitalSubring_coe_iSup_of_chain

/-- info: 'MathAbstract.Transferred.NonUnitalSubsemiring_mem_iSup_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.NonUnitalSubsemiring_mem_iSup_of_chain

/-- info: 'MathAbstract.Transferred.Subalgebra_mem_iSup_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.Subalgebra_mem_iSup_of_chain

/-- info: 'MathAbstract.Transferred.Subfield_isMulCommutative_iSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathAbstract.Transferred.Subfield_isMulCommutative_iSup

end MathAbstract.Challenge
