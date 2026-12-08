# Phase-0 Independent Adversarial Audit & Gate Report (`adversary`)

- **Scope:** Wave 1 / Phase 0 Offline `Init`+`Std` (`Lean v4.36.0`, `2,918` public theorems across `8` modules) + Rust Engine (`mathabstract-engine`) + Python Topology / FCA / HiGHS MILP + Lean Verifier (`std_scout`).
- **Verdict:** **`GO_PHASE1` (Conditional Engineering Note: upgrade `Verifier.lean` to multi-site proof-term splicing before scoring Phase-1 Mathlib MDL wins).**

---

## 1. Independent Verification Suite Results

| Gate / Runner | Result | Runtime | Scope Verified |
|---|---|---:|---|
| `cargo test --release` (`rust_engine/`) | **6 / 6 PASS** | `0.04 s` | S-expr roundtrip, `(C1)`/`(C3)` cost guards, 40-deep `Dual`/`Op`-NNF involution, `isProp` sort guard, type-index guard, AC-bag flattening, `DTS-EGAU` > Stitch synthetic duality |
| `uv run ruff check python/ tests/` | **0 errors** | `< 0.5 s` | Full Python package + adversarial test suite hygiene |
| `uv run pytest tests/ -v` | **22 / 22 PASS** | `33.89 s` | Live Lean 4.36.0 `TransparencyMode.instances` diamond probe, live `verifier` diamond/`D0`-`D3`/`sorryAx` rejection, live Rust binary adversarial fixtures, read-only SQLite transitive zero-leak check on `manifests/phase1_split.json`, FCA Duquenne–Guigues basis exactness, HiGHS MILP Pareto global optimum, live Phase-0 JSONL schema & gate verification |

---

## 2. Phase-0 Quantitative Audit Table (`2,918` Public `Init`/`Std` Theorems)

| Method / Engine | Elapsed (ms) | Candidates (Sem / Boilerplate) | `sum_delta_m_skel_est` (bits) | Verified Rows (`kernel_pass` / `admissible` / `sorryAx` / bad axioms) | Key Audit Observation |
|---|---:|---:|---:|---|---|
| `exporter` (Lean `v4.36.0`) | `41,355` | `2,918` decls | — | `425` `(C1)` certs, `13,674` `(C2)` insts, `1,824` `(C3)` irrel | `avg_dag`: `203.04` (raw) → `197.29` (`no_c15`) → **`121.00`** (`c0_c4`, `-40.41%`); boilerplate consts `24,992 → 85` (**`-99.66%`**) |
| `native_au` (Lean-native) | **`1,945`** | `771` patterns | — | — | `1,789 ms` JSON parse + **`156 ms`** bucketing/AU (`369` buckets, `20,447` pairs); fastest pure-syntactic AU baseline |
| `no_c15_stitch` (Rust) | `12,191` | `100` (`33` / **`67`**) | `212,903.9` *(boilerplate)* | — | Corpus bits `9,101,900` — confirms severe raw-`Expr` boilerplate inflation without `(C1.5)` |
| `b0_stitch` (Rust) | `7,609` | `100` (`100` / **`0`**) | `90,064.1` | — | **`(C1.5)` FP reduction = `100.0%` (`67 → 0`, gate `>= 80%` PASS)**; corpus bits `3,762,681` (`-58.7%`) |
| `b1_stitch` (Rust) | `8,904` | `100` (`100` / **`0`**) | `90,221.0` | `25` (`25` / `0` / `0` / `0`) | Strongest syntactic baseline on `Init.Data.{List,Array,Option}` (sparse order duality) |
| `b2_lgg` (Rust) | `5,976` | `100` (`100` / **`0`**) | `58,642.2` | — | Closest syntactic LGG comparator to Lean `native_au` (`3.07×` slower due to 39.7 MB JSONL parse) |
| `dts_egau` (Rust) | `63,691` | `100` (`100` / **`0`**) | `66,443.2` (`+13.3%` vs `b2_lgg`) | `25` (`25` / `0` / `0` / `0`) | `300,215` e-nodes, `2,998` R1 merges, **`0` sort-mismatch merges**, **`2,222` unsafe type-index rewrites blocked**; well inside `<= 30 min` Phase-1 ceiling |

---

## 3. Execution-Proven Blockers Caught & Resolved During Wave 1 Audit

Initial adversarial verification (`19/22 PASS`) exposed **3 `PROVEN_BLOCKER` defects** in `lean_env/std_scout/MathAbstract/Verifier.lean`, all patched by `infra-scout` (#26) and re-verified green (`22/22 PASS`):

1. **`PROVEN_BLOCKER #1` (Fixed):** `checkDiamondInstancesGate` previously looked up `clsToSids[anc]` only, letting conflicting child-class diamonds (`LeftLE` vs `RightLE` sharing `LE` under distinct `shared_id`s) bypass `withTransparency .instances <| Meta.isDefEq`. Now checks `(sids1, sids2, ancSids)` and rejects unshared child-class diamonds (`diamond_instances_pass: false`).
2. **`PROVEN_BLOCKER #2` (Fixed):** `Verifier.lean` previously missed pattern-level `sorryAx`/disallowed axioms, lacked `D0` `to_dual`/`to_additive` orbit detection, and exempted anchor self-copies from `D0-Exact-DefEq`. Now enforces pre-kernel `sorryAx`/axiom scanning, BFS `D0-Existing-Dual-Orbit`, and self-copy rejection (`D0-Exact-DefEq`).
3. **`PROVEN_BLOCKER #3` (Fixed):** `Verifier.lean` previously stamped `admissible: true` when only `1/25` downstream decls had `expr_const_present: true` and emitted literal `:= by sorry` in `lean_decl_code`. Now enforces `>= 3` verified `expr_const_present` rewrites across `>= 2` modules (`tier != "L0"`, `delta_heartbeats_pct <= 25%`) and emits clean non-`sorry` annotations (`:= <kernel-verified Expr term; 0 sorryAx>`).

---

## 4. Phase-0 Verdict & Mandatory Phase-1 Engineering Prerequisite

- **Phase-0 Gate Decision:** **`GO_PHASE1`**
  - `(C1.5)` boilerplate FP reduction = **`100.0%`** (`>= 80%` required) — **PASS**.
  - Zero `sorryAx` & foundational axioms only (`{propext, Classical.choice, Quot.sound}`) — **PASS**.
  - Sealed `manifests/phase1_split.json` (`164` disc / `13` ho_in / `disc_to_ho_leak = 0`, independently verified transitively against `mathlib_dag.sqlite`) + `manifests/subobject_14_families.json` + FCA Duquenne–Guigues exact basis — **PASS**.
  - **Rust vs Lean-Native Assessment:** Lean `native_au` (`1.95 s`) is `3.1×` faster than Rust `b2_lgg` (`5.98 s`) for simple syntactic bucketing, while full 3-view `Dual`/`Op`-NNF + AC-bag `dts_egau` (`63.7 s`, `300K` e-nodes) runs cleanly well within Phase-1 budgets (`<= 30 min`, `<= 16 GiB` RSS).
- **Mandatory Phase-1 Prerequisite (Before Scoring Phase-1 `Mathlib.Order.Heyting.Hom`):**
  - On Phase 0, `verifier` honestly produced **`0` admissible multi-site abstractions** because its Phase-0 proof-term constructor copies `firstCi` (yielding `expr_const_present = true` on only `1` anchor decl rather than splicing a genuinely generalized helper lemma across `>= 3` decls / `>= 2` modules).
  - Wave 2 / Phase 1 MUST implement true **multi-site generalized helper synthesis + `Expr` sub-DAG / `InfoTree`-anchored splicing** in `Verifier.lean` (plus real surface token delta measurement instead of `0.45 * savedBitsEst`) so `b1_stitch` and `dts_egau` compete head-to-head on genuine `>= 3`-decl / `>= 2`-module kernel-verified rewrites!
