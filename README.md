<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="MathAbstract (v1.0.1): Autonomous Dual-Track Mathematical Abstraction Invention Engine for Lean 4.36.0 & Mathlib4" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/MathAbstract/releases/tag/v1.0.1"><img src="https://img.shields.io/github/v/release/inSeas0n/MathAbstract?style=flat-square&color=7472fe&label=Release" alt="Release v1.0.1"></a>
  <a href="https://doi.org/10.5281/zenodo.25025982"><img src="https://img.shields.io/badge/v1.0.1_DOI-10.5281%2Fzenodo.25025982-7472fe?style=flat-square" alt="v1.0.1 DOI"></a>
  <a href="https://doi.org/10.5281/zenodo.25025981"><img src="https://img.shields.io/badge/Concept_DOI-10.5281%2Fzenodo.25025981-5c6370?style=flat-square" alt="Concept DOI"></a>
  <a href="https://github.com/inSeas0n/MathAbstract/actions/workflows/verify.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/MathAbstract/verify.yml?branch=main&style=flat-square&label=CI" alt="MathAbstract CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/Code-Apache--2.0-3085ff?style=flat-square" alt="Code License: Apache-2.0"></a>
  <a href="LICENSE-DATA-CC0"><img src="https://img.shields.io/badge/Reports_%26_Data-CC0--1.0-30b89b?style=flat-square" alt="Data License: CC0-1.0"></a>
  <a href="https://orcid.org/0009-0007-1081-324X"><img src="https://img.shields.io/badge/ORCID-0009--0007--1081--324X-a6ce39?style=flat-square&logo=orcid&logoColor=white" alt="ORCID"></a>
  <a href="https://jordanendres.com/systems#math-abstract"><img src="https://img.shields.io/badge/Synthesis_Hub-jordanendres.com-7472fe?style=flat-square" alt="Synthesis Hub"></a>
  <a href="https://jordanendres.com/notes#mathabstract-phase1"><img src="https://img.shields.io/badge/Phase_1_Audit-HARD__KILL-fc413f?style=flat-square" alt="Phase-1 HARD_KILL Note"></a>
</p>

# MathAbstract (`v1.0.1`)

**Version `v1.0.1` DOI:** [`10.5281/zenodo.25025982`](https://doi.org/10.5281/zenodo.25025982) *(Concept: [`10.5281/zenodo.25025981`](https://doi.org/10.5281/zenodo.25025981))* · **Showcase:** [jordanendres.com/systems#math-abstract](https://jordanendres.com/systems#math-abstract) · **Phase-1 Audit Note:** [jordanendres.com/notes#mathabstract-phase1](https://jordanendres.com/notes#mathabstract-phase1)

> **Autonomous Dual-Track Mathematical Abstraction Invention Engine for Lean 4.36.0 & Mathlib4 — combining Dependent-Telescope Slotted E-Graph Anti-Unification (`DTS-EGAU`), Formal Concept Analysis (Duquenne–Guigues), HiGHS MILP selection, and a Mathlib4 PR-ready `SetLike.DirectedSupClosed` core module.**

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dual-track-arch-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/dual-track-arch-light.svg">
    <img alt="MathAbstract Dual-Track Architecture contrasting Phase-1 equational HARD_KILL with Phase-2 Track-1 FCA synthesis of SetLike.DirectedSupClosed across 14 Mathlib4 families" src="assets/dual-track-arch-light.svg" width="100%">
  </picture>
</p>

## Highlights & Honest Research Results

MathAbstract evaluates two distinct tracks of automated mathematical abstraction discovery under strict, sealed, kernel-checked falsification gates:

### 1. Phase 2 Breakthrough — Autonomous Structural Concept Synthesis (`SetLike.DirectedSupClosed`)
- **Zero Hardcoded Discovery Lists:** Over live Mathlib4 `v4.36.0` (`fc4f59e577fe`), Track-1 Formal Concept Analysis (Duquenne–Guigues canonical implication basis) autonomously discovered **`14` subobject families** (`Subsemigroup`, `Submonoid`, `Subgroup`, `Subsemiring`, `Subring`, `NonUnitalSubsemiring`, `NonUnitalSubring`, `Submodule`, `Subalgebra`, `NonUnitalSubalgebra`, `NonUnitalStarSubalgebra`, `Subfield`, `IntermediateField`, `FirstOrder.Language.Substructure`) sharing a 7-implication closure lattice.
- **Diamond-Free 1-Axiom `Prop` Mixin:** Synthesized `SetLike.DirectedSupClosed` (1 axiom on `sSup`, avoiding universe-trapping `ι` and eliminating typeclass data diamonds by kernel proof irrelevance), automatically recovering inverted `mem ↔ coe` dependencies across families (e.g., `FirstOrder.Language.Substructure` `mem_only_missing_coe` vs. `Subalgebra` `coe_only_missing_mem`).
- **Measured Compression & Missing Mathlib4 Theorems:**
  - `14` bridge instances, `8` universal factored theorems proved once, **`65` verified 1-line forwarding replacements** (`148` body tokens vs. `124,958` original), and **`45` genuinely missing Mathlib4 `v4.36.0` theorems (`T_new`)**.
  - Full research artifact (`lean_env/mathlib_scout/Generated/DirectedSupClosed.lean`) compiles under Lean `v4.36.0` with `rc = 0`, `diamond_gate_ok = True`, `sorry_free = True`, standard axioms only (`[propext, Classical.choice, Quot.sound]`).
- **Mathlib4 PR-Ready Core Module (`mathlib4_pr/DirectedSupClosed.lean`):**
  - Refactored from the raw research artifact to pass all 8 Mathlib4 `v4.36.0` upstream PR/linter standards: Apache-2.0 header, `module` + `@[expose] public section`, `#norm_imports`-verified minimal imports (`public import Mathlib.Data.Finset.Defs`, `public import Mathlib.Order.CompleteLattice.Defs`, private `import Mathlib.Order.CompleteLattice.Finset`), no redundant `outParam` (respecting `SetLike`'s convention), strict `<= 100`-character line limit (max 99), Unicode `↦` lambdas, zero `#eval`/`#print`/`#check` hash commands, full module & declaration docstrings (`docBlame`), clean compilation with `lake env lean -D warningAsError=true -D autoImplicit=false` (`rc = 0`, 0 warnings, 0 `sorry`), and Batteries `#lint` (15 linters, 0 errors).

### 2. Phase 1 Honest Negative Result (`HARD_KILL` on `Mathlib.Order.Heyting.Hom`)
- On the sealed Phase-1 equational split of `Mathlib.Order.Heyting.Hom` (`3,693` discovery theorems, `1,561` sealed holdout theorems, `0` leak, SHA-256 `4c4dbccd...`), our Rust `DTS-EGAU` engine proposed `100` candidates (`47` missed by `B0`/`B1` Stitch) and passed `40` through syntax/type verification, but **0 candidates passed the strict positive-compression HiGHS MILP admissibility gate** (`ΔM_skel = 0.0`, `ΔM_surf = 0.0`), triggering an explicit **`HARD_KILL`** verdict (`reports/phase1_report.md`).
- Publishing both the Phase-2 structural breakthrough and the Phase-1 equational falsification boundary preserves strict scientific reproducibility.

## Repository Architecture

- `mathlib4_pr/DirectedSupClosed.lean` — Minimal, linter-clean, PR-ready Mathlib4 `v4.36.0` core module (PR 1 of a split upstream submission).
- `lean_env/mathlib_scout/Generated/DirectedSupClosed.lean` — Full 14-family research witness generated by Track-1 FCA (with all 65 forwarding proofs and 45 `T_new` theorems).
- `rust_engine/` — Standalone Rust crate (`stitch_core` baselines `B0`/`B1`/`B2` + bounded Dependent-Telescope Slotted E-Graph Anti-Unification `DTS-EGAU`).
- `python/mathabstract/` — Cold topology oracle, Track-1 FCA Duquenne–Guigues concept synthesizer, HiGHS MILP selector, and staged phase runner.
- `lean_env/std_scout/` — Zero-dependency Lean `v4.36.0` Phase-0 exporter, canonicalizer (`C0`–`C4`), and kernel/heartbeat gate over `Init` + `Std`.
- `lean_env/mathlib_scout/` — Isolated Lean `v4.36.0` + `mathlib4@v4.36.0` verification harness.
- `contracts/ir_schema.md` — Locked wire contract between Lean `MetaM`, Rust `DTS-EGAU`, and Python FCA/MILP.
- `manifests/` & `reports/` — Sealed SHA-256 splits, 14-family manifests, and Phase 0–2 audit reports.
- `tests/` — Adversarial unit, diamond-gate, dual-NNF termination, `Prop`/type-safety, PR-module style, and phase-gate test suite (29 tests).

## Quick Verification

```bash
# 1. Rust DTS-EGAU & Stitch baseline build + unit tests
cd rust_engine && cargo build --release && cargo test --release && cd ..

# 2. Python lint & adversarial gate test suite
uv sync --group dev
uv run ruff check python/ tests/
uv run pytest tests/ -q

# 3. Compile Mathlib4 PR-ready core module with warnings-as-errors (requires mathlib_scout cache)
cd lean_env/mathlib_scout
lake env lean -D warningAsError=true ../../mathlib4_pr/DirectedSupClosed.lean
```

## Author & AI Disclosure

**Jordan D. Endres** — Independent Researcher ([https://jordanendres.com](https://jordanendres.com), [jdendres93@gmail.com](mailto:jdendres93@gmail.com)).

*AI Assistance Disclosure:* This work made use of **Gemini 4 Neon xHigh** AI assistance for Rust/Python/Lean tooling engineering and refactoring. All mathematical statements, formal kernel checks (`lake env lean`), Rust/Python test suites, and phase-gate evaluations were independently verified by the author. Note: Any upstream Mathlib4 Zulip RFC or GitHub PR discussion must be authored strictly by hand in compliance with the Mathlib4 community AI policy.

## Licensing

- **Software, Rust/Python engine, and Lean 4 code** (`mathlib4_pr/`, `rust_engine/`, `python/`, `lean_env/`, `tests/`): **Apache-2.0** (Mathlib4-compatible) — see [LICENSE](LICENSE).
- **Experimental manifests, reports, and audit tables** (`manifests/`, `reports/`, `artifacts/*.json`): **CC0 1.0 Universal (Public Domain)** — see [LICENSE-DATA-CC0](LICENSE-DATA-CC0).
