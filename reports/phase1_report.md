# Phase 1 Scout Report: `Mathlib.Order.Heyting.Hom` (Mathlib4 `v4.36.0`)

- **Sealed Split SHA-256:** `4c4dbccd72bc1b2c611ec9b294529126096c6e13f44a99354c3f159005764a66` (`disc_to_ho_leak = 0`)
- **Exported Theorems:** Discovery = `3693`, Sealed Holdout `H_in` = `1561`
- **Phase-1 Gate Verdict:** **`HARD_KILL`** (sound=`True`, rel_skel_over_b1=`0.0`, rel_surf_over_b1=`0.0`, wall=`1.974 min`)

## Method Comparison (Discovery Split)

| Method | Elapsed (ms) | Candidates (Sem / BP / Stitch-Missed) | Raw `sum_delta_m_skel_est` | Verified / Admissible | HiGHS MILP Selected | MILP `ΔM_skel` | MILP `ΔM_surf` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `no_c15_stitch` | 4958.8 | 30 / 70 / 0 | 63799.7 | 0 / 0 | 0 | 0.0 | 0.0 |
| `b0_stitch` | 1372.3 | 54 / 0 / 0 | 11146.6 | 40 / 0 | 0 | 0.0 | 0.0 |
| `b1_stitch` | 1290.9 | 54 / 0 / 0 | 11146.6 | 40 / 0 | 0 | 0.0 | 0.0 |
| `b2_lgg` | 1890.2 | 59 / 0 / 0 | 13480.6 | 40 / 0 | 0 | 0.0 | 0.0 |
| `dts_egau` | 29338.2 | 100 / 0 / 47 | 140249.2 | 40 / 0 | 0 | 0.0 | 0.0 |

