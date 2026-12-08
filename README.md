# MathAbstract — Autonomous Mathematical Abstraction Invention Engine (Lean 4.36.0 / Mathlib4)

Standalone, kernel-verified **Dual-Track Equational + Structural Abstraction Engine** for Lean 4 (`v4.36.0`) and Mathlib4.

## Architecture
- `contracts/ir_schema.md`: Locked wire contract between Lean `MetaM`, Rust `stitch_core` / DTS-EGAU, and Python FCA / HiGHS MILP / runner.
- `lean_env/std_scout/`: Zero-dependency Lean `v4.36.0` Phase-0 exporter, canonicalizer (`C0`–`C4`), local cleanup control, AU-MTW weakener, and kernel/heartbeat gate over built-in `Init` + `Std`.
- `lean_env/mathlib_scout/`: Isolated Lean `v4.36.0` + `mathlib4@v4.36.0` project using targeted `.olean.private` cache hydration (`lake exe cache get`).
- `rust_engine/`: Standalone Rust crate (`stitch_core` parity baselines `B0`/`B1`/`B2` + bounded Dependent-Telescope Slotted E-Graph Anti-Unification `DTS-EGAU`).
- `python/mathabstract/`: Cold topology oracle (`mathlib_dag.sqlite` read-only), Track-1 FCA Duquenne–Guigues concept synthesizer, HiGHS MILP selector, and staged phase runner.
- `tests/`: Independent adversarial unit/counterexample & gate verification suite.
