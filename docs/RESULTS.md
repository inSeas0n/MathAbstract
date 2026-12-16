# MathAbstract (`v2.0.0`) Synthesis Results & Honest Phase-1 Audit

Companion research-results reference to [`../README.md`](../README.md). Repository layout and upstream packaging details live in [`ARCHITECTURE.md`](ARCHITECTURE.md).

MathAbstract evaluates two distinct tracks of automated mathematical abstraction discovery under strict, sealed, kernel-checked falsification gates:

## 1. Stacked Mathlib4 PR Suite — `SetLike.DirectedSupClosed` (`mathlib4_pr/`, 11 Modules)

- **Zero-Hardcoded FCA Synthesis Scaled to `34` Families across `9` Mathlib4 Domains:** Built from the Phase-2 Track-1 Duquenne–Guigues Formal Concept Analysis discovery (`14` initial families → `34` unified subobject families across Groups/Actions, Rings/Ideals, Modules/Algebras/Star/Lie, Fields, First-Order Logic, Geometry, Order, and Topology).
- **10× Expansion of `IsCompactlyGenerated` in Mathlib4 (`3 -> 33`):** `SetLike.isCompactlyGenerated_of_galoisInsertion` proves `IsCompactlyGenerated` once for every `DirectedSupClosed` `SetLike` complete lattice with a `GaloisInsertion`, contributing **`30` brand-new concrete `IsCompactlyGenerated` instances** (expanding Mathlib4 from `3` to `33` concrete subobject families) with zero typeclass diamonds against `Submodule`, `LieSubmodule`, and `IntermediateField`.
- **Kernel-Verified Scope & Hygiene:**
  - **`323` theorems (`406` kernel declarations)** across 11 modular Lean 4 files (`0` `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only, **`0` Batteries `#lint` issues**, clean under `lake env lean -D warningAsError=true -D autoImplicit=false`, `<= 100`-char lines).
  - **`+0` transitive Mathlib4 import bloat** across all 12 checked concrete target modules starting at `Mathlib.Algebra.Group.Subsemigroup.Membership`.
  - **`3` kernel-verified sharpness counterexamples** (`Closeds ℝ`, `Opens ℝ`, `UpperSet Bool`) proving every hypothesis is necessary.

## 2. Track-1 FCA Next-Cluster Breakthrough — `SetLikeNext` (`mathlib4_pr_next/`, 3 Modules)

Running zero-hardcoded Lean 4 `MetaM` mining + Duquenne–Guigues FCA over **`13,242` live Mathlib4 `v4.36.0` declarations (`44` `SetLike` families / `39` root families)** independently ranked the next highest-ROI structural abstractions ([`../reports/track1_fca_next_clusters.md`](../reports/track1_fca_next_clusters.md)), implemented and kernel-verified with **`107` kernel declarations, `100` theorems, `0` Batteries `#lint` issues, and `+0` transitive imports** (`191` imports on Layer 0):

- **`SetLikeNext.InfClosed` (`227` lines, `+0` imports):** 1-axiom `Prop` mixin for arbitrary infima (`29` root / `34` all families, `170` duplicated lemmas), 3 constructors, full `coe`/`mem` infimum/top API, and the complete **Moore Closure Theorem** (`mooreClosure`, `mooreGI`, `infClosed_iff_exists_galoisInsertion`).
- **`SetLikeNext.MapComap` (`274` lines, `+0` imports):** Zero-typeclass universal Galois transport (`23` lemmas for `gc_map_comap`, monotonicity, `bot`/`top`/`sup`/`inf`/`sSup`/`iSup`/`sInf`/`iInf`, adjunction, `map_closure`, and `id`/`comp` functoriality) factored purely from `(hmap : ∀ p, (map p : Set B') = f '' p)` and `(hcomap : ∀ q, (comap q : Set B) = f ⁻¹' q)` (`28` root families, `366` existing decls, `446` empty cells).
- **`SetLikeNext.BirkhoffFrink` (`376` lines):**
  - **Galois-Insertion-Free Birkhoff–Frink:** `[InfClosed A B] [DirectedSupClosed A B] => IsCompactlyGenerated A`.
  - **Universal Algebraic Noetherian / ACC Theorem:** `WellFoundedGT A <-> ∀ a, IsCompactElement a <-> ∀ a, ∃ t : Finset B, mooreClosure (t : Set B) = a`.
  - **Complete `2×2` Orthogonal Sharpness Separation:** `(1,1)` 32 algebraic/logic/geometry/order families, `(1,0)` `Closeds ℝ`, `(0,1)` `Opens ℝ` (`¬ IsCompactlyGenerated`), `(0,0)` `UpperSet Bool`.
  - **`34` concrete `SetLike.InfClosed` instances** across 9 domains + **`13` kernel-verified 1-line `MapComap` witnesses**.

## 3. Phase 1 Honest Negative Result (`HARD_KILL` on `Mathlib.Order.Heyting.Hom`)

- On the sealed Phase-1 equational split of `Mathlib.Order.Heyting.Hom` (`3,693` discovery theorems, `1,561` sealed holdout theorems, `0` leak, SHA-256 `4c4dbccd...`), our Rust `DTS-EGAU` engine proposed `100` candidates (`47` missed by `B0`/`B1` Stitch) and passed `40` through syntax/type verification, but **0 candidates passed the strict positive-compression HiGHS MILP admissibility gate** (`ΔM_skel = 0.0`, `ΔM_surf = 0.0`), triggering an explicit **`HARD_KILL`** verdict ([`../reports/phase1_report.md`](../reports/phase1_report.md)).
- Publishing both the Phase-2 structural breakthroughs and the Phase-1 equational falsification boundary preserves strict scientific reproducibility.
