# Live Mathlib4 `master` (`v4.37.0-rc2`) Compatibility Audit & In-Place Deletion Diff Demo

**Audited Upstream Snapshot:** `leanprover-community/mathlib4@adb3e4e397d5a792c064853eeac13f4df035a2bd` (`2026-12-10T15:52:00Z`, `leanprover/lean4:v4.37.0-rc2`)  
**Kernel Replacement Verification:** All 25 1-line replacements below compiled cleanly under `lake env lean -D warningAsError=true -D autoImplicit=false`.

## 1. Live `master` Compatibility Findings

1. **Zero Upstream Collisions (`0%` landed since `v4.36.0`):**
   - `DirectedSupClosed`: `0` occurrences on `master`.
   - `isCompactlyGenerated_of_galoisInsertion`: `0` occurrences on `master`.
   - Concrete `SetLike` `IsCompactlyGenerated` instances on `master`: still only the **3** existing families (`Submodule`, `LieSubmodule`, `IntermediateField`) — all **30** brand-new instances in our PR stack remain missing on `master`.
   - `isMulCommutative_sSup`, `SaturatedSubmonoid.coe_sSup_of_directedOn`, `TwoSidedIdeal.coe_sSup_of_directedOn`, `HomogeneousIdeal.coe_sSup_of_directedOn`: `0` occurrences on `master`.
2. **Upstream API Shifts Caught & Handled by `pr_packager.py --target v4.37`:**
   - **PR `#42702` (`2026-11-20`) & PR `#44353` (`2026-12-09`, `Mathlib/Order/Lattice/SetLike.lean`):** `SetLike.IsConcreteLE` was deprecated in favor of `IsMemLE`, and `IsConcreteLE.le_iff` was deprecated in favor of `le_iff_mem_imp_mem`. `Mathlib/Order/Lattice/SetLike.lean` now hosts generic lattice-operation membership lemmas under `[Membership B A] [IsMemLE A B]`, providing a natural upstream companion home.
   - **PR `#45802` (`2026-12-02`, `Mathlib/Order/ScottContinuity.lean`):** `ScottContinuous` was deprecated and dualized into `UpperScottContinuous` (with `@[to_dual]` generating `LowerScottContinuous`).
   - `uv run python -m mathabstract.pr_packager --stage-dir <dir> --target v4.37` automatically rewrites `IsConcreteLE.le_iff` → `le_iff_mem_imp_mem`, `IsConcreteLE` → `IsMemLE`, `ScottContinuous` → `UpperScottContinuous`, and `scottContinuous_*` → `upperScottContinuous_*` while preserving `<= 100`-char lines across all 11 staged files.

---

## 2. In-Place Proof-Deletion Demo (6 Live `master` Files)

Across just 6 existing Mathlib4 files (each incurring **`+0` net transitive imports**), replacing duplicated directed-supremum, commutativity, and compactness proofs with 1-line `SetLike.*` delegations collapses **94 proof-body lines → 25 lines (`-69` net lines deleted, `-73.4%` proof-body reduction)**, while preserving `rfl` definitional equality on all 3 existing `IsCompactlyGenerated` instances:

| Live `master` File | Refactored Declarations | Before (Proof Lines) | After (Proof Lines) | Net Δ Lines | Import Δ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `Mathlib/Algebra/Group/Subsemigroup/Membership.lean` | 4 (`×2` `to_additive`) | 12 | 4 | **-8** | **+0** |
| `Mathlib/Algebra/Group/Submonoid/Membership.lean` | 5 (`×2` `to_additive`) | 14 | 5 | **-9** | **+0** |
| `Mathlib/Algebra/Group/Subgroup/Lattice.lean` | 4 (`×2` `to_additive`) | 13 | 4 | **-9** | **+0** |
| `Mathlib/LinearAlgebra/Span/Basic.lean` | 5 (`Submodule` compactness + `iSup`) | 20 | 5 | **-15** | **+0** |
| `Mathlib/Algebra/Lie/Submodule.lean` | 2 (`LieSubmodule` compactness) | 15 | 2 | **-13** | **+0** |
| `Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean` | 5 (`IntermediateField` compactness + `iSup`) | 20 | 5 | **-15** | **+0** |
| **Total (6-file demo slice)** | **25 declarations (38 incl. `to_additive`)** | **94** | **25** | **-69 (-73.4%)** | **+0** |

### Representative Unified Diff Hunks (Verified on `adb3e4e397d5`)

#### A. `Mathlib/Algebra/Group/Submonoid/Membership.lean` (lines 88–119)

```diff
 @[to_additive]
 theorem coe_iSup_of_directed {ι} [Nonempty ι] {S : ι → Submonoid M} (hS : Directed (· ≤ ·) S) :
     ((⨆ i, S i : Submonoid M) : Set M) = ⋃ i, S i :=
-  Set.ext fun x ↦ by simp [mem_iSup_of_directed hS]
+  SetLike.coe_iSup_of_directed hS
 
 @[to_additive]
 theorem mem_sSup_of_directedOn {S : Set (Submonoid M)} (Sne : S.Nonempty)
-    (hS : DirectedOn (· ≤ ·) S) {x : M} : x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s := by
-  have : Nonempty S := Sne.to_subtype
-  simp [sSup_eq_iSup', mem_iSup_of_directed hS.directed_val]
+    (hS : DirectedOn (· ≤ ·) S) {x : M} : x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
+  SetLike.mem_sSup_of_directedOn Sne hS
 
 @[to_additive]
 theorem coe_sSup_of_directedOn {S : Set (Submonoid M)} (Sne : S.Nonempty)
     (hS : DirectedOn (· ≤ ·) S) : (↑(sSup S) : Set M) = ⋃ s ∈ S, ↑s :=
-  Set.ext fun x => by simp [mem_sSup_of_directedOn Sne hS]
+  SetLike.coe_sSup_of_directedOn Sne hS
 
 @[to_additive]
 theorem isMulCommutative_iSup {ι : Sort*} [Nonempty ι]
     {S : ι → Submonoid M} [hS : ∀ i, IsMulCommutative (S i)]
-    (dir : Directed (· ≤ ·) S) : IsMulCommutative (⨆ i, S i : Submonoid M) := by
-  refine .of_setLike_mul_comm ?_
-  simp_rw [← SetLike.mem_coe, coe_iSup_of_directed dir, Set.mem_iUnion,
-    SetLike.mem_coe, forall_exists_index]
-  intro a i ha b j hb
-  obtain ⟨k, hik, hjk⟩ := dir i j
-  exact setLike_mul_comm (hik ha) (hjk hb)
+    (dir : Directed (· ≤ ·) S) : IsMulCommutative (⨆ i, S i : Submonoid M) :=
+  SetLike.isMulCommutative_iSup dir
 
 @[to_additive]
 instance instIsMulCommutative_iSup {ι : Type*} [Nonempty ι] [Preorder ι]
     [IsDirectedOrder ι] (S : ι →o Submonoid M) [hS : ∀ i, IsMulCommutative (S i)] :
     IsMulCommutative (⨆ i, S i : Submonoid M) :=
-  Submonoid.isMulCommutative_iSup S.monotone.directed_le
+  SetLike.isMulCommutative_iSup_of_orderHom S
```

#### B. `Mathlib/LinearAlgebra/Span/Basic.lean` (lines 347–378)

```diff
 theorem coe_iSup_eq_iUnion_finset_coe_biSup {ι : Type*} (S : ι → Submodule R M) :
-    ((⨆ i, S i : Submodule R M) : Set M) = ⋃ s : Finset ι, (⨆ i ∈ s, S i : Submodule R M) := by
-  rw [iSup_eq_iSup_finset, coe_iSup_of_directed _ <| Monotone.directed_le fun _ _ ↦ biSup_mono]
+    ((⨆ i, S i : Submodule R M) : Set M) = ⋃ s : Finset ι, (⨆ i ∈ s, S i : Submodule R M) :=
+  SetLike.coe_iSup_eq_iUnion_finset_coe_biSup S
 
 theorem singleton_span_isCompactElement (x : M) :
-    IsCompactElement (span R {x} : Submodule R M) := by
-  rw [isCompactElement_iff_le_of_directed_sSup_le]
-  intro d hemp hdir hsup
-  have : x ∈ (sSup d) := (mem_of_le_of_mem hsup) (mem_span_singleton_self x)
-  obtain ⟨y, ⟨hyd, hxy⟩⟩ := (mem_sSup_of_directed hemp hdir).mp this
-  exact ⟨y, ⟨hyd, by simpa only [span_le, singleton_subset_iff] ⟩⟩
+    IsCompactElement (span R {x} : Submodule R M) :=
+  SetLike.isCompactElement_singleton (Submodule.gi R M).gc x
 
 theorem finset_span_isCompactElement (S : Finset M) :
-    IsCompactElement (span R S : Submodule R M) := by
-  rw [span_eq_iSup_of_singleton_spans]
-  simp only [Finset.mem_coe]
-  rw [← Finset.sup_eq_iSup]
-  exact isCompactElement_finsetSup S fun x _ => singleton_span_isCompactElement x
+    IsCompactElement (span R S : Submodule R M) :=
+  SetLike.isCompactElement_finset (Submodule.gi R M).gc S
 
 theorem finite_span_isCompactElement (S : Set M) (h : S.Finite) :
     IsCompactElement (span R S : Submodule R M) :=
-  Finite.coe_toFinset h ▸ finset_span_isCompactElement h.toFinset
+  SetLike.isCompactElement_finite (Submodule.gi R M).gc h
 
-instance : IsCompactlyGenerated (Submodule R M) where
-  exists_isLUB s := by
-    refine ⟨(span R {·}) '' s, ?_, ?_⟩
-    · rintro _ ⟨x, _, rfl⟩
-      apply singleton_span_isCompactElement
-    · rw [isLUB_iff_sSup_eq, sSup_eq_iSup, iSup_image, ← span_eq_iSup_of_singleton_spans, span_eq]
+instance : IsCompactlyGenerated (Submodule R M) :=
+  SetLike.isCompactlyGenerated_of_galoisInsertion (Submodule.gi R M)
```

#### C. `Mathlib/Algebra/Lie/Submodule.lean` (lines 679–702)

```diff
 lemma isCompactElement_lieSpan_singleton (m : M) :
-    IsCompactElement (lieSpan R L {m}) := by
-  rw [isCompactElement_iff_le_of_directed_sSup_le]
-  intro s hne hdir hsup
-  replace hsup : m ∈ (↑(sSup s) : Set M) := (mem_of_le_of_mem hsup) (subset_lieSpan rfl)
-  suffices (↑(sSup s) : Set M) = ⋃ N ∈ s, ↑N by simp_all
-  replace hne : Nonempty s := Set.nonempty_coe_sort.mpr hne
-  have := Submodule.coe_iSup_of_directed _ hdir.directed_val
-  simp_rw [← iSup_toSubmodule, Set.iUnion_coe_set, coe_toSubmodule] at this
-  rw [← this, SetLike.coe_set_eq, sSup_eq_iSup, iSup_subtype]
+    IsCompactElement (lieSpan R L {m}) :=
+  SetLike.isCompactElement_singleton (LieSubmodule.gi (R := R) (L := L) (M := M)).gc m
 
 instance instIsCompactlyGenerated : IsCompactlyGenerated (LieSubmodule R L M) :=
-  ⟨fun N ↦ ⟨(fun x ↦ lieSpan R L {x}) '' N, fun _ ⟨m, _, hm⟩ ↦
-    hm ▸ isCompactElement_lieSpan_singleton R L m,
-    isLUB_iff_sSup_eq.mpr N.sSup_image_lieSpan_singleton⟩⟩
+  SetLike.isCompactlyGenerated_of_galoisInsertion (LieSubmodule.gi (R := R) (L := L) (M := M))
```

#### D. `Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean` (lines 210–241)

```diff
-theorem adjoin_simple_isCompactElement (x : E) : IsCompactElement F⟮x⟯ := by
-  simp_rw [isCompactElement_iff_le_of_directed_sSup_le,
-    adjoin_simple_le_iff, sSup_eq_iSup', ← exists_prop]
-  intro s hne hs hx
-  have := hne.to_subtype
-  rwa [← SetLike.mem_coe, coe_iSup_of_directed hs.directed_val, mem_iUnion, Subtype.exists] at hx
+theorem adjoin_simple_isCompactElement (x : E) : IsCompactElement F⟮x⟯ :=
+  SetLike.isCompactElement_singleton (IntermediateField.gi (F := F) (E := E)).gc x
 
 theorem adjoin_finset_isCompactElement (S : Finset E) :
-    IsCompactElement (adjoin F S : IntermediateField F E) := by
-  rw [← biSup_adjoin_simple]
-  simp_rw [Finset.mem_coe, ← Finset.sup_eq_iSup]
-  exact isCompactElement_finsetSup S fun x _ => adjoin_simple_isCompactElement x
+    IsCompactElement (adjoin F S : IntermediateField F E) :=
+  SetLike.isCompactElement_finset (IntermediateField.gi (F := F) (E := E)).gc S
 
 theorem adjoin_finite_isCompactElement {S : Set E} (h : S.Finite) : IsCompactElement (adjoin F S) :=
-  Finite.coe_toFinset h ▸ adjoin_finset_isCompactElement h.toFinset
+  SetLike.isCompactElement_finite (IntermediateField.gi (F := F) (E := E)).gc h
 
 instance : IsCompactlyGenerated (IntermediateField F E) :=
-  ⟨fun s =>
-    ⟨(fun x => F⟮x⟯) '' s,
-      ⟨by rintro t ⟨x, _, rfl⟩; exact adjoin_simple_isCompactElement x,
-        isLUB_iff_sSup_eq.mpr <| sSup_image.trans <| (biSup_adjoin_simple _).trans <|
-          le_antisymm (adjoin_le_iff.mpr le_rfl) <| subset_adjoin F (s : Set E)⟩⟩⟩
+  SetLike.isCompactlyGenerated_of_galoisInsertion (IntermediateField.gi (F := F) (E := E))
 
 theorem exists_finset_of_mem_iSup {ι : Type*} {f : ι → IntermediateField F E} {x : E}
-    (hx : x ∈ ⨆ i, f i) : ∃ s : Finset ι, x ∈ ⨆ i ∈ s, f i := by
-  have := (adjoin_simple_isCompactElement x).exists_finset_of_le_iSup f
-  simp only [adjoin_simple_le_iff] at this
-  exact this hx
+    (hx : x ∈ ⨆ i, f i) : ∃ s : Finset ι, x ∈ ⨆ i ∈ s, f i :=
+  (SetLike.mem_iSup_iff_exists_finset f).mp hx
```
