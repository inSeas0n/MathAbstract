<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="MathAbstract (v2.0.0): Autonomous Dual-Track Mathematical Abstraction Invention Engine for Lean 4.36.0 and Mathlib4" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/MathAbstract/releases/tag/v2.0.0"><img src="https://img.shields.io/github/v/release/inSeas0n/MathAbstract?style=flat-square&color=7472fe&label=Release" alt="Release v2.0.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25062816"><img src="https://img.shields.io/badge/v2.0.0_DOI-10.5281%2Fzenodo.25062816-7472fe?style=flat-square" alt="v2.0.0 DOI"></a>
  <a href="https://github.com/inSeas0n/MathAbstract/actions/workflows/verify.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/MathAbstract/verify.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0_%2F_CC0--1.0-3085ff?style=flat-square" alt="Licenses: Apache-2.0 and CC0-1.0"></a>
  <a href="https://jordanendres.com/systems#math-abstract"><img src="https://img.shields.io/badge/Hub-jordanendres.com-7472fe?style=flat-square" alt="Synthesis Hub"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · Related: [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [`Engram`](https://github.com/inSeas0n/Engram) · [`lattice-covering-records`](https://github.com/inSeas0n/lattice-covering-records) · [Agent Index](llms.txt) · [All 16 Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# MathAbstract (`v2.0.0`)

**MathAbstract** is an autonomous dual-track mathematical abstraction invention engine for Lean 4.36.0 and Mathlib4 combining Rust Dependent-Telescope Slotted E-Graph Anti-Unification (`DTS-EGAU`), Track-1 Formal Concept Analysis (Duquenne–Guigues), and HiGHS MILP selection. Over 13,242 live Mathlib4 declarations it synthesizes a complete 11-module `SetLike.DirectedSupClosed` PR stack and 3-module `SetLikeNext` suite (`423` kernel-checked theorems, `0` `#lint` issues) alongside an honest Phase-1 `HARD_KILL` equational falsification boundary.

### Key Verified Results (`v2.0.0`)

| Track / Artifact | Scope | Key Result | Verification Status |
| :--- | :--- | :--- | :--- |
| **`SetLike.DirectedSupClosed` PR Stack** (`11` modules) | `34` Mathlib4 families (`9` domains) | **`+30` `IsCompactlyGenerated` (`3 -> 33`) · `-69` LOC (`-73.4%`)** | **`323` thms · `+0` imports · `0` `#lint`** |
| **`SetLikeNext`: `InfClosed` & `MapComap`** (`2` modules) | `13,242` live `v4.36.0` decls | **Moore Closure + zero-typeclass `gc_map_comap` (`23` lemmas)** | **`+0` imports (`191` Layer 0) · `0` `#lint`** |
| **`SetLikeNext.BirkhoffFrink`** (`1` module) | `34` `InfClosed` + `13` `MapComap` | **GI-free Birkhoff–Frink + Universal Noetherian/ACC + `2×2` sharp** | **`100` thms (`107` decls) · `0` `sorry`** |
| **Upstream `mathlib4` `v4.37` Packager** (`pr_packager.py`) | `#44353` & `#45802` migrations | **Automated `IsMemLE` & `UpperScottContinuous` staging** | **`36` Python + `8` Rust tests pass** |
| **Phase-1 Equational Audit (`Heyting.Hom`)** | `3,693` train / `1,561` holdout | **`100` proposed / `40` typed / `0` MILP compression (`ΔM = 0`)** | **Honest `HARD_KILL` ([Phase-1 note](https://jordanendres.com/notes#mathabstract-phase1))** |

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dual-track-arch-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/dual-track-arch-light.svg">
    <img alt="MathAbstract Dual-Track Architecture contrasting Phase-1 equational HARD_KILL with Phase-2 Track-1 FCA synthesis of DirectedSupClosed, InfClosed, MapComap, and Birkhoff-Frink across 34 Mathlib4 families" src="assets/dual-track-arch-light.svg" width="100%">
  </picture>
</p>

## 60-Second Quickstart & Verification

```bash
# 1. Rust DTS-EGAU & Stitch baseline build + unit tests
cd rust_engine && cargo build --release && cargo test --release && cd ..

# 2. Python lint, PR-stack hygiene audit & full test suite
uv sync --group dev
uv run ruff check python/ tests/
uv run python -m mathabstract.pr_packager --audit
uv run pytest tests/ -q

# 3. Strict Lean 4.36.0 build (requires hydrated lean_env/mathlib_scout cache)
cd lean_env/mathlib_scout && lake build DirectedSupClosed DirectedSupClosed.Sharpness SetLikeNext.BirkhoffFrink
```

## Deep-Dive Documentation

- **Synthesis Results & Phase-1 Audit:** [`docs/RESULTS.md`](docs/RESULTS.md) — Complete `DirectedSupClosed` (11 modules), `SetLikeNext` (`InfClosed`, `MapComap`, `BirkhoffFrink`), `2×2` sharpness separation, and Phase-1 `HARD_KILL` details.
- **Architecture & Upstream Staging:** [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — Directory layout, `pr_packager.py` `v4.37` migration, and in-place `-69` LOC Mathlib4 diff demo.
- **Reports & Upstream Roadmap:** [`mathlib4_pr/PR_ROADMAP.md`](mathlib4_pr/PR_ROADMAP.md) · [`reports/track1_fca_next_clusters.md`](reports/track1_fca_next_clusters.md) · [`reports/phase1_report.md`](reports/phase1_report.md) · [`reports/upstream_master_diff_demo.md`](reports/upstream_master_diff_demo.md).
- **Preprint PDF (`CC-BY-4.0`, 7 pp):** [jordanendres.com/papers/mathabstract.pdf](https://jordanendres.com/papers/mathabstract.pdf) ([`paper/main.tex`](paper/main.tex))
- **Agent & Archival Metadata:** [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md) · [`CITATION.cff`](CITATION.cff) · Concept DOI [`10.5281/zenodo.25025981`](https://doi.org/10.5281/zenodo.25025981) (prior `v1.0.1`: [`25025982`](https://doi.org/10.5281/zenodo.25025982)).

<details>
<summary>BibTeX Citation (MathAbstract v2.0.0)</summary>

```bibtex
@software{endres2026mathabstract,
  author       = {Jordan D. Endres},
  title        = {MathAbstract: Autonomous Dual-Track Mathematical Abstraction Invention Engine for Lean 4.36.0 and Mathlib4},
  year         = {2026},
  month        = dec,
  version      = {2.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25062816},
  url          = {https://doi.org/10.5281/zenodo.25062816}
}
```

</details>

## Licensing & Attribution

- **Code & Lean 4 Modules** (`mathlib4_pr/`, `mathlib4_pr_next/`, `rust_engine/`, `python/`, `lean_env/`, `tests/`): **Apache-2.0** ([LICENSE](LICENSE)). **Manifests & Reports** (`manifests/`, `reports/`, `artifacts/*.json`): **CC0-1.0** ([LICENSE-DATA-CC0](LICENSE-DATA-CC0)).
- **Author:** Jordan D. Endres — Independent Researcher ([jordanendres.com](https://jordanendres.com) · [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [jdendres93@gmail.com](mailto:jdendres93@gmail.com)).

*AI Assistance Disclosure:* Research tooling, formalization scripts, and manuscript drafts are developed with AI assistance (Gemini 4 Neon xHigh); all mathematical statements, Lean 4 / Z3 proofs, and empirical benchmarks are independently machine-verified and human-reviewed. Any upstream Mathlib4 Zulip RFC or GitHub PR discussion is authored strictly by hand per the Mathlib4 community AI policy.

*Affiliation Disclaimer:* This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
