# WP-5C Data Notes (`stage5_track_5c_lean_1100`)

**Authoritative Verdict**: `FALLBACK_RETAINED` (`milestone_5c_1_gate = "NO-GO"`, `lean_numerical_certificate = false`; see `summary.json` and `STAGE5_LEAN_COST_CURVE.json`).  
**Preserved Pure Lean 4.34.1 All-Density Record**: $C \le \frac{1141033081649}{1000000000000} = \mathbf{1.141033081649}$ (`lean/PerdewSunSchurPSD/M1MellinCertified.lean`, completely untouched; zero `M1Int*` files added to `lean/PerdewSunSchurPSD/`).

---

## 1. What Was Built and Verified

1. **20 Real High-Degree Offline Covers (`cover/*.json`, `trust: external_only`)**:
   - Generated with 192-bit `Arb` enclosures (total degree $d \in \{4, 6, 8, 10\}$ on `[2^{-32}, 1] × [0, 64]`, exact integer power-to-Bernstein transform and dyadic de Casteljau) across 12 rank-7 covers (`1.0999`, `1.105`, `1.115`) and 8 rank-6 covers (`1.105`, `1.115`).
   - All **116,080** Bernstein leaf nodes across all 20 covers passed independent 80-bit fixed-point center replay (`failed_fixed_centre_leaves = 0`).
   - For the `< 1.100` target (`10999/10000`, rank 7, 4 widths, 25 knots, 24 Gaussian groups, exact objective including `c0` verified `< 10999/10000 < 11/10`), real total panel counts drop from Stage 4's `17,047` (degree 2) to:
     - Degree 4: `5,524` panels
     - Degree 6: `2,967` panels (`2,567` Taylor)
     - Degree 8: `2,148` panels
     - Degree 10: `1,805` panels
2. **43 Pure-Kernel Lean 4.34.1 Prototype Modules (`proto/M1Int*.lean`)**:
   - All 43 prototype modules compiled cleanly with `-DwarningAsError=true` and passed forbidden-construct scan and transitive axiom audit (**775** public theorems total, including **560** zero-axiom data-shard theorems).
   - Peak RSS measured via `/usr/bin/time -v`: Mathlib-free `Init` data shards `≤ 1,161,536 KiB` (`1.11 GiB < 2 GiB` cap); Mathlib real-analysis prototypes `≤ 7,611,048 KiB` (`7.26 GiB < 7.8 GiB` cap).
   - `proto/M1IntSoundness.lean` proves (with zero `sorry` / zero custom axioms): signed integer polynomial enclosure, dyadic exponential anchor and power reduction, rational $\pi$ and prefactor enclosures, arbitrary-order directional Taylor inequality, tensor dimension and non-negativity, two-hat profile floors including interior knots, contact objective and integrability, unconditional tail/corner regions ($0 < \theta \le 2^{-30}$, $u \ge 58$, $0 < u \le 2^{-48}$), and the conditional master theorems `finite_of_interior` and `countable_of_interior` plugging into `M1ContactBridge.m1_mellin_contact_bound_ennreal` / `m1_mellin_contact_bound_countable_trace` under an explicit `InteriorBound` hypothesis.

---

## 2. Why Milestone 5C-1 Issued `NO-GO` (`FALLBACK_RETAINED`)

Two concrete, measured gates failed the `STAGE5_PLAN.md` Revision 3 45-minute (`2,700 s`) end-to-end budget:

1. **Projected Center-Coefficient Kernel Checks Alone Exceed 45 Minutes**:
   - Even for the fastest sampled degree-6 center check (`14.31 s` per 24-group center, `proto/M1IntJetD6R7G1115.lean`) under an optimistic 8-slot parallel ceiling (before adding remainder bounds, direct panels, global tiling, or final glue):
     - `1.0999` (rank 7, deg 6, `2,567` Taylor panels): **`4,593.51 s` (`76.56 min`)** `> 2,700 s`
     - `1.105` (rank 7, deg 6, `2,322` Taylor panels): **`4,164.21 s` (`69.40 min`)** `> 2,700 s`
     - `1.115` (rank 7, deg 6, `2,109` Taylor panels): **`3,777.84 s` (`62.96 min`)** `> 2,700 s`
   - Conservative 1-slot queue wall times are multi-hour across all 20 covers.
2. **Interior Bridge Incomplete (`InteriorBound` Outstanding)**:
   - Because the measured resource gate already exceeded the 45-minute cap across all tiers (`1.0999`, `1.105`, `1.115`), the remaining interior links (`InteriorBound` on $2^{-30} < \theta \le 1$, $2^{-48} < u < 58$: deriving all coefficient rows from Gram parameters, bounding full order $d+1$ remainders in Lean, direct panels, global tiling, and final unconditional glue) were not executed.

Accordingly, per `STAGE5_PLAN.md` fallback policy, all prototype files remain quarantined inside `stage5_track_5c_lean_1100/`, zero unregistered modules were placed in `lean/PerdewSunSchurPSD/`, and the existing pure Lean 4.34.1 all-density record $C \le 1.141033081649$ remains intact and verified.
