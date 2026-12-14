<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="MathAbstract (v2.0.0): Autonomous Dual-Track Mathematical Abstraction Invention Engine for Lean 4.36.0 & Mathlib4" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/MathAbstract/releases/tag/v2.0.0"><img src="https://img.shields.io/github/v/release/inSeas0n/MathAbstract?style=flat-square&color=7472fe&label=Release" alt="Release v2.0.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25062816"><img src="https://img.shields.io/badge/v2.0.0_DOI-10.5281%2Fzenodo.25062816-7472fe?style=flat-square" alt="v2.0.0 DOI"></a>
  <a href="https://doi.org/10.5281/zenodo.25025981"><img src="https://img.shields.io/badge/Concept_DOI-10.5281%2Fzenodo.25025981-5c6370?style=flat-square" alt="Concept DOI"></a>
  <a href="https://github.com/inSeas0n/MathAbstract/actions/workflows/verify.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/MathAbstract/verify.yml?branch=main&style=flat-square&label=CI" alt="MathAbstract CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/Code-Apache--2.0-3085ff?style=flat-square" alt="Code License: Apache-2.0"></a>
  <a href="LICENSE-DATA-CC0"><img src="https://img.shields.io/badge/Reports_%26_Data-CC0--1.0-30b89b?style=flat-square" alt="Data License: CC0-1.0"></a>
  <a href="https://orcid.org/0009-0007-1081-324X"><img src="https://img.shields.io/badge/ORCID-0009--0007--1081--324X-a6ce39?style=flat-square&logo=orcid&logoColor=white" alt="ORCID"></a>
  <a href="https://jordanendres.com/systems#math-abstract"><img src="https://img.shields.io/badge/Synthesis_Hub-jordanendres.com-7472fe?style=flat-square" alt="Synthesis Hub"></a>
  <a href="https://jordanendres.com/notes#mathabstract-phase1"><img src="https://img.shields.io/badge/Phase_1_Audit-HARD__KILL-fc413f?style=flat-square" alt="Phase-1 HARD_KILL Note"></a>
</p>

# MathAbstract (`v2.0.0`)

**Version `v2.0.0` DOI:** [`10.5281/zenodo.25062816`](https://doi.org/10.5281/zenodo.25062816) *(Concept: [`10.5281/zenodo.25025981`](https://doi.org/10.5281/zenodo.25025981); prior `v1.0.1`: [`10.5281/zenodo.25025982`](https://doi.org/10.5281/zenodo.25025982))* · **Showcase:** [jordanendres.com/systems#math-abstract](https://jordanendres.com/systems#math-abstract) · **Phase-1 Audit Note:** [jordanendres.com/notes#mathabstract-phase1](https://jordanendres.com/notes#mathabstract-phase1)

> **Autonomous Dual-Track Mathematical Abstraction Invention Engine for Lean 4.36.0 & Mathlib4 — combining Dependent-Telescope Slotted E-Graph Anti-Unification (`DTS-EGAU`), Track-1 Formal Concept Analysis (Duquenne–Guigues), HiGHS MILP selection, a complete 11-module Mathlib4 PR-ready `SetLike.DirectedSupClosed` stack (`34` families, `30` new `IsCompactlyGenerated` instances), and Track-1 FCA next-cluster modules (`InfClosed`, `MapComap`, Galois-insertion-free Birkhoff–Frink, Universal Noetherian/ACC, and `2×2` sharpness).**

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dual-track-arch-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/dual-track-arch-light.svg">
    <img alt="MathAbstract Dual-Track Architecture contrasting Phase-1 equational HARD_KILL with Phase-2 Track-1 FCA synthesis of DirectedSupClosed, InfClosed, MapComap, and Birkhoff-Frink across 34 Mathlib4 families" src="assets/dual-track-arch-light.svg" width="100%">
  </picture>
</p>

## Highlights & Honest Research Results

MathAbstract evaluates two distinct tracks of automated mathematical abstraction discovery under strict, sealed, kernel-checked falsification gates:

### 1. Stacked Mathlib4 PR Suite — `SetLike.DirectedSupClosed` (`mathlib4_pr/`, 11 Modules)
- **Zero-Hardcoded FCA Synthesis Scaled to `34` Families across `9` Mathlib4 Domains:** Built from the Phase-2 Track-1 Duquenne–Guigues Formal Concept Analysis discovery (`14` initial families → `34` unified subobject families across Groups/Actions, Rings/Ideals, Modules/Algebras/Star/Lie, Fields, First-Order Logic, Geometry, Order, and Topology).
- **10× Expansion of `IsCompactlyGenerated` in Mathlib4 (`3 → 33`):** `SetLike.isCompactlyGenerated_of_galoisInsertion` proves `IsCompactlyGenerated` once for every `DirectedSupClosed` `SetLike` complete lattice with a `GaloisInsertion`, contributing **`30` brand-new concrete `IsCompactlyGenerated` instances** (expanding Mathlib4 from `3` to `33` concrete subobject families) with zero typeclass diamonds against `Submodule`, `LieSubmodule`, and `IntermediateField`.
- **Kernel-Verified Scope & Hygiene:**
  - **`323` theorems (`406` kernel declarations)** across 11 modular Lean 4 files (`0` `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only, **`0` Batteries `#lint` issues**, clean under `lake env lean -D warningAsError=true -D autoImplicit=false`, `<= 100`-char lines).
  - **`+0` transitive Mathlib4 import bloat** across all 12 checked concrete target modules starting at `Mathlib.Algebra.Group.Subsemigroup.Membership`.
  - **`3` kernel-verified sharpness counterexamples** (`Closeds ℝ`, `Opens ℝ`, `UpperSet Bool`) proving every hypothesis is necessary.
- **Live `mathlib4` `master` (`v4.37.0-rc2`) Staging & In-Place Diff Demo:**
  - `python/mathabstract/pr_packager.py` (`--target v4.36.0 | v4.37`) automatically stages the 11 modules to upstream Mathlib4 paths and migrates live `master` renames (`#44353` `IsConcreteLE → IsMemLE` / `le_iff_mem_imp_mem`; `#45802` `ScottContinuous → UpperScottContinuous`).
  - Kernel-verified in-place replacement demo (`reports/upstream_master_diff_demo.md`) cuts **`94 → 25` proof-body lines (`-69` net lines / `-73.4%`)** across 6 concrete Mathlib4 files with `+0` imports; see `mathlib4_pr/PR_ROADMAP.md` and `reports/zulip_rfc_draft.md`.

### 2. Track-1 FCA Next-Cluster Breakthrough — `SetLikeNext` (`mathlib4_pr_next/`, 3 Modules)
Running zero-hardcoded Lean 4 `MetaM` mining + Duquenne–Guigues FCA over **`13,242` live Mathlib4 `v4.36.0` declarations (`44` `SetLike` families / `39` root families)** independently ranked the next highest-ROI structural abstractions (`reports/track1_fca_next_clusters.md`), implemented and kernel-verified with **`107` kernel declarations, `100` theorems, `0` Batteries `#lint` issues, and `+0` transitive imports** (`191` imports on Layer 0):
- **`SetLikeNext.InfClosed` (`227` lines, `+0` imports):** 1-axiom `Prop` mixin for arbitrary infima (`29` root / `34` all families, `170` duplicated lemmas), 3 constructors, full `coe`/`mem` infimum/top API, and the complete **Moore Closure Theorem** (`mooreClosure`, `mooreGI`, `infClosed_iff_exists_galoisInsertion`).
- **`SetLikeNext.MapComap` (`274` lines, `+0` imports):** Zero-typeclass universal Galois transport (`23` lemmas for `gc_map_comap`, monotonicity, `bot`/`top`/`sup`/`inf`/`sSup`/`iSup`/`sInf`/`iInf`, adjunction, `map_closure`, and `id`/`comp` functoriality) factored purely from `(hmap : ∀ p, (map p : Set B') = f '' p)` and `(hcomap : ∀ q, (comap q : Set B) = f ⁻¹' q)` (`28` root families, `366` existing decls, `446` empty cells).
- **`SetLikeNext.BirkhoffFrink` (`376` lines):**
  - **Galois-Insertion-Free Birkhoff–Frink:** `[InfClosed A B] [DirectedSupClosed A B] ⇒ IsCompactlyGenerated A`.
  - **Universal Algebraic Noetherian / ACC Theorem:** `WellFoundedGT A ↔ ∀ a, IsCompactElement a ↔ ∀ a, ∃ t : Finset B, mooreClosure (t : Set B) = a`.
  - **Complete `2×2` Orthogonal Sharpness Separation:** `(1,1)` 32 algebraic/logic/geometry/order families, `(1,0)` `Closeds ℝ`, `(0,1)` `Opens ℝ` (`¬ IsCompactlyGenerated`), `(0,0)` `UpperSet Bool`.
  - **`34` concrete `SetLike.InfClosed` instances** across 9 domains + **`13` kernel-verified 1-line `MapComap` witnesses**.

### 3. Phase 1 Honest Negative Result (`HARD_KILL` on `Mathlib.Order.Heyting.Hom`)
- On the sealed Phase-1 equational split of `Mathlib.Order.Heyting.Hom` (`3,693` discovery theorems, `1,561` sealed holdout theorems, `0` leak, SHA-256 `4c4dbccd...`), our Rust `DTS-EGAU` engine proposed `100` candidates (`47` missed by `B0`/`B1` Stitch) and passed `40` through syntax/type verification, but **0 candidates passed the strict positive-compression HiGHS MILP admissibility gate** (`ΔM_skel = 0.0`, `ΔM_surf = 0.0`), triggering an explicit **`HARD_KILL`** verdict (`reports/phase1_report.md`).
- Publishing both the Phase-2 structural breakthroughs and the Phase-1 equational falsification boundary preserves strict scientific reproducibility.

## Repository Architecture

- `mathlib4_pr/` — Complete 11-module, linter-clean, Mathlib4 PR-ready `DirectedSupClosed` stack (`PR_ROADMAP.md` + `DirectedSupClosed.lean` + `DirectedSupClosed/*.lean`).
- `mathlib4_pr_next/SetLikeNext/` — 3-module Track-1 FCA next-cluster stack (`InfClosed.lean`, `MapComap.lean`, `BirkhoffFrink.lean`).
- `python/mathabstract/` — Cold topology oracle, Track-1 FCA Duquenne–Guigues concept synthesizer, HiGHS MILP selector, staged phase runner, and `pr_packager.py` (`--audit`, `--target v4.36.0 | v4.37`).
- `rust_engine/` — Standalone Rust crate (`stitch_core` baselines `B0`/`B1`/`B2` + bounded Dependent-Telescope Slotted E-Graph Anti-Unification `DTS-EGAU`).
- `lean_env/std_scout/` — Zero-dependency Lean `v4.36.0` Phase-0 exporter, canonicalizer (`C0`–`C4`), and kernel/heartbeat gate over `Init` + `Std`.
- `lean_env/mathlib_scout/` — Isolated Lean `v4.36.0` + `mathlib4@v4.36.0` verification harness (including the initial 14-family `Generated/DirectedSupClosed.lean` Phase-2 witness).
- `contracts/ir_schema.md` — Locked wire contract between Lean `MetaM`, Rust `DTS-EGAU`, and Python FCA/MILP.
- `manifests/` & `reports/` — Sealed SHA-256 splits, 14-family manifests, Phase 0–2 audits, `upstream_master_diff_demo.md`, `track1_fca_next_clusters.md`, and `zulip_rfc_draft.md`.
- `tests/` — Adversarial unit, diamond-gate, dual-NNF termination, `Prop`/type-safety, phase-gate, PR-stack (`test_mathlib4_pr_suite.py`), and `SetLikeNext` (`test_mathlib4_pr_next.py`) test suite (`36` Python + `8` Rust tests).

## Quick Verification

```bash
# 1. Rust DTS-EGAU & Stitch baseline build + unit tests
cd rust_engine && cargo build --release && cargo test --release && cd ..

# 2. Python lint, PR-stack hygiene audit & full test suite
uv sync --group dev
uv run ruff check python/ tests/
uv run python -m mathabstract.pr_packager --audit
uv run pytest tests/ -q

# 3. Strict Lean 4.36.0 build (requires hydrated mathlib_scout cache)
cd lean_env/mathlib_scout
lake build DirectedSupClosed DirectedSupClosed.Sharpness SetLikeNext.BirkhoffFrink
lake env lean -D warningAsError=true -D autoImplicit=false ../../mathlib4_pr_next/SetLikeNext/BirkhoffFrink.lean
```

## Author & AI Disclosure

**Jordan D. Endres** — Independent Researcher ([https://jordanendres.com](https://jordanendres.com), [jdendres93@gmail.com](mailto:jdendres93@gmail.com)).

*AI Assistance Disclosure:* This work made use of **Gemini 4 Neon xHigh** AI assistance for Rust/Python/Lean tooling engineering and refactoring. All mathematical statements, formal kernel checks (`lake env lean`), Rust/Python test suites, and phase-gate evaluations were independently verified by the author. Note: Any upstream Mathlib4 Zulip RFC or GitHub PR discussion must be authored strictly by hand in compliance with the Mathlib4 community AI policy.

*Affiliation Disclaimer:* This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.

## Licensing

- **Software, Rust/Python engine, and Lean 4 code** (`mathlib4_pr/`, `mathlib4_pr_next/`, `rust_engine/`, `python/`, `lean_env/`, `tests/`): **Apache-2.0** (Mathlib4-compatible) — see [LICENSE](LICENSE).
- **Experimental manifests, reports, and audit tables** (`manifests/`, `reports/`, `artifacts/*.json`): **CC0 1.0 Universal (Public Domain)** — see [LICENSE-DATA-CC0](LICENSE-DATA-CC0).
