# MathAbstract (`v2.0.0`) Architecture & Upstream Mathlib4 Packaging

Companion architectural reference to [`../README.md`](../README.md). Detailed synthesis results and Phase-1 honest negative audit live in [`RESULTS.md`](RESULTS.md).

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

## Live `mathlib4` `master` (`v4.37.0-rc2`) Staging & In-Place Diff Demo

- `python/mathabstract/pr_packager.py` (`--target v4.36.0 | v4.37`) automatically stages the 11 modules to upstream Mathlib4 paths and migrates live `master` renames (`#44353` `IsConcreteLE -> IsMemLE` / `le_iff_mem_imp_mem`; `#45802` `ScottContinuous -> UpperScottContinuous`).
- Kernel-verified in-place replacement demo ([`../reports/upstream_master_diff_demo.md`](../reports/upstream_master_diff_demo.md)) cuts **`94 -> 25` proof-body lines (`-69` net lines / `-73.4%`)** across 6 concrete Mathlib4 files with `+0` imports; see [`../mathlib4_pr/PR_ROADMAP.md`](../mathlib4_pr/PR_ROADMAP.md) and [`../reports/zulip_rfc_draft.md`](../reports/zulip_rfc_draft.md).

## Full Verification Commands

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
