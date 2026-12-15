# Stage 6 Technical Plan (Revision 4) — Exact `0.867` Perdew–Sun Breakthrough & Pure-Lean 4.34.1 Formalization Upgrade

- **Branch / Base Commit**: `t3/w4-perdew-sun-bound` on locked Stage 5 + 5B + 5C commit `1d9ba43c086435671125f7d092ada29fff314f7b` (design passed two independent family-disjoint reviews).
- **Pre-Probe Evidence Base** (relative to `attempts/Conjectures/W4_PerdewSunNewTools/`):
  - `stage6_probe_6a0_break_0867/PROBE_6A0_RESULT.json`: Step 340 passed C++17 `--standard` continuum cover (`423,743` leaves, `133.56 s`) + 192-bit `Arb` audit (`2,496` subcells from standard log: `757` at `shift=0`, `1,739` at `shift=28`; `9` corners; `20/20` Laguerre identities; `3/3` negative rejections) at **$C \le 1.092336019893 < C_{0.867} = 0.867 \cdot 2^{1/3} = 1.092351550259$** (`cube_sign_0867 = -1`, margin `1.553e-5`, unpolarized constant $C/2^{1/3} < 0.867$); Step 354 quantized to `1.092312879265` (`margin = 3.867e-5`, `0` deficit across `9.5M` offset holdout points; continuum cover not yet run); Step 365 trained to `1.092279776531` (`7.18e-5` below $C_{0.867}$, still descending); `--conservative` cover was `not_run` in the probe.
  - `stage6_probe_6b0_lean_compact_cert/PROBE_6B0_RESULT.json`: `TIERED-GO`. Audited W4-2 (`t3/atomic-ionization-proof`, commit `ce5482dc`). Live 1-shard pure-`Init` `decide +kernel` benchmarks: `BenchShard` (`1,081` leaves in `43.04 s`, `39.81 ms/leaf`, `2,388 B/leaf`, `RssAnon = 945,768 KiB = 923.6 MiB`, `#print axioms = [propext]`), `Anchor384` (`384` anchors in `4.01 s`, `1,836,528 B = 1.751 MiB` `.olean`, 0 axioms), `VecFour` (`8` centers packed hex literals in `43.99 s`, `5,079,544 B = 4.844 MiB` `.olean`, `5,454,091 B` source). Partial-component 8-slot projection for the Stage 5 degree-6 cover ($C = 1.0998994056123017 < 10999/10000 < 11/10$) is `1,949.82 s` (`32.5 min`) / `2,333.25 s` (`38.9 min` with legacy non-shard proxy) and `1.748 GiB` `.olean` (excluding direct leaves, real-to-integer soundness, and full gluing); raw pre-expanded `VecFour` sources across 321 files would occupy `5,454,091 × 321 = 1,750,763,211 B = 1.751 GB ≈ 1.631 GiB`, motivating the on-the-fly 2D integer-jet gate in Phase 0 of Track 6B-2.
  - `stage6_probe_6b1_lean_bridge_map/BRIDGE_BLUEPRINT.md` & `PROBE_6B1_RESULT.json`: 14-module additive Lean 4.34.1 continuous-analysis bridge DAG (`PerdewSunSchurPSD6`), live-verified Mathlib 4.34.1 lemma inventory, kernel-checked `lag` recursion and `phase_re`/`phase_im`, and measured import-probe `RssAnon = 1,337–2,362 MiB = 1.306–2.307 GiB` (`< 4 GiB`). Note: three mathematical errors and the DAG placement of `S6Laguerre` in `BRIDGE_BLUEPRINT.md` are explicitly superseded in §4 below.
- **Host Resources**: 160 CPU cores, 417 GiB available RAM. Strict CPU/RAM-only execution (`OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1`, ZERO GPU/Slurm, single Lean process `RssAnon < 4 GiB`).
- **Terminology Discipline**: Throughout all Stage 6 code, artifacts, reports, and paper text, strictly distinguish the single-spin constant $C$, the Dirac enhancement factor $F_x = C / C_{\mathrm{Dirac}}$ (threshold $1.174$, i.e. $C_{\mathrm{PS}} \approx 1.092437214474$), and the unpolarized decimal constant $C / 2^{1/3}$ (Perdew–Sun 2022 Eq. (34) / Crisostomo et al. 2023 Eq. (36) threshold $0.867$, i.e. $C_{0.867} = 0.867 \cdot 2^{1/3} \approx 1.092351550259$). Never write imprecise shorthand like "`C < 0.867`".

---

## 1. Non-Negotiable Red Lines & Immutability Boundaries

1. **Zero Modifications to Frozen Baseline (`1d9ba43c086435671125f7d092ada29fff314f7b`)**:
   - **DO NOT touch** any of the 34 signed-off `.lean` modules in `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/`, nor `lean/verify_all.sh`, `lean/PerdewSunSchurPSD/FullAxiomAudit.log`, `lakefile.toml`, `lean-toolchain`, `scripts/verify_axioms.sh`, `scripts/build_queue.sh`, or any frozen earlier directory (`m1_all_density`, `m1_beyond`, `m1_cert_10938`, `m1_push_1174`, `m2_ueg`, `m3_n2`, `track_a_proj_wigner`, `stage3_*`, `stage4_*`, `stage5_*`).
   - Do NOT add any `.lean` file inside `lean/PerdewSunSchurPSD/` (`verify_all.sh` step 0 fails on unregistered `.lean` files). All Stage 6 Lean modules live in new sibling directories `lean/PerdewSunSchurPSD6/` (Track 6B-1) and `lean/PerdewSunSchurPSD6Cert/` (Track 6B-2), compiled directly via `scripts/build_queue.sh lake env lean -DwarningAsError=true -o .lake/build/lib/lean/<Dir>/<RelMod>.olean <src>.lean` (NEVER invoking `lake build Mathlib.*`).
   - **Mandatory Non-Overwriting Baseline Verification**: Because `lean/verify_all.sh` overwrites tracked `FullAxiomAudit.log` via `mv -f` unless `--log` is passed, and `$TMPDIR` may be unset, EVERY baseline check MUST run under `set -euo pipefail`, create an explicit isolated temp directory, and pass **quoted** Git pathspecs (so Git expands globs and catches whole-directory deletions) against the locked commit `1d9ba43c086435671125f7d092ada29fff314f7b`:
     ```bash
     set -euo pipefail
     BASELINE_TMP="$(mktemp -d)"
     trap 'rm -rf "$BASELINE_TMP"' EXIT
     bash attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_all.sh --log "$BASELINE_TMP/verify_all_baseline.log"
     git diff --exit-code 1d9ba43c086435671125f7d092ada29fff314f7b -- \
       attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD \
       attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_all.sh \
       lakefile.toml lean-toolchain scripts/verify_axioms.sh scripts/build_queue.sh \
       attempts/Conjectures/W4_PerdewSunNewTools/m1_all_density \
       attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond \
       attempts/Conjectures/W4_PerdewSunNewTools/m1_cert_10938 \
       attempts/Conjectures/W4_PerdewSunNewTools/m1_push_1174 \
       attempts/Conjectures/W4_PerdewSunNewTools/m2_ueg \
       attempts/Conjectures/W4_PerdewSunNewTools/m3_n2 \
       attempts/Conjectures/W4_PerdewSunNewTools/track_a_proj_wigner \
       'attempts/Conjectures/W4_PerdewSunNewTools/stage3_*' \
       'attempts/Conjectures/W4_PerdewSunNewTools/stage4_*' \
       'attempts/Conjectures/W4_PerdewSunNewTools/stage5_*'
     ```
2. **Lean Kernel Trust, Forbidden Constructs, & Build Queue Contract**:
   - Zero `sorry`, `admit`, `native_decide`, `ofReduceBool`, `Lean.trustCompiler`, `axiom`, `opaque`, `constant`, `unsafe`, `partial`, `run_cmd`, `elab`, `elab_rules`, `syntax`, `macro`, `macro_rules`, `implemented_by`, or `@[extern]` in every Stage 6 `.lean` file (scanned recursively, including nested `AnchorShards/` and `TileShards/`).
   - Every public theorem across all Stage 6 modules is audited via `./scripts/verify_axioms.sh` with full qualified declaration names and origin-module checks:
     * General analysis / soundness / assembly modules: `axioms ⊆ {propext, Classical.choice, Quot.sound}`;
     * Pure-`Init` data shards (`AnchorShards/*`, `TileShards/*`, `*Core.lean`): separately enforced **`axioms ⊆ {propext}`** (zero `Classical.choice`, zero `Quot.sound`, zero `ofReduceBool`, zero `Lean.trustCompiler`).
   - **Unified Build Queue**: Per `scripts/build_queue.sh:2–3, 9` (`slots=${CRNT_BUILD_SLOTS:-8}` at line 9; line 10 sets threads; shared lock directory and uniform slot count across all worktrees), ALL Lean builds in both Track 6B-1 and Track 6B-2 MUST execute through `scripts/build_queue.sh` with uniform **`CRNT_BUILD_SLOTS=8`** (and `CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2`); Track 6B-1 internally limits its own concurrent worker processes to `≤ 4` while passing `CRNT_BUILD_SLOTS=8` so lock-slot invariants are preserved.
   - Single Lean process peak `RssAnon < 4 GiB` verified empirically by `/proc/<pid>/status` sampling and recorded per module (including every Mathlib soundness/assembly module!).
3. **Git Hygiene, Source-Size Discipline, & Zero New Hash Checks**:
   - Local atomic commit(s) on `t3/w4-perdew-sun-bound` ONLY (**NEVER `git push`**).
   - No `.olean`, `.work/`, temporary binaries, or raw generated `.lean` source bloat `> 100 MiB` committed to git.
   - Strict RFC 8259 JSON (`allow_nan=False`), zero personal absolute home/mount paths in any committed artifact, plan, report, or paper (use relative paths or environment variables such as `$HOME`, `$TECTONIC_BIN`, `$MATH_VENV_PYTHON`).
   - Do NOT introduce new hash checks (use direct byte comparison `cmp -s` when checking verbatim file equality).
   - Note that root `.gitignore:12` excludes `*.pdf`: `paper/main.pdf` and figure PDFs are compiled cleanly locally for delivery/verification and are NOT force-committed unless already tracked (`git ls-files` determines tracking).

---

## 2. Exact Write Boundaries & Concurrency Map

All three engineering tracks (Track 6A, Track 6B-1, Track 6B-2) have **strictly disjoint write allowlists** during parallel execution once this plan passes dual cross-model `go`. Track 6C runs strictly AFTER Track 6A, Track 6B-1, and Track 6B-2 are frozen and signed off:

| Track | Write Allowlist (Exclusive During Active Phase) | Concurrency / Thread Cap |
|---|---|---|
| **Track 6A** | `attempts/Conjectures/W4_PerdewSunNewTools/stage6_track_6a_break_0867/` (EXCLUDING `ANALYSIS.md`, owned by Track 6C after Track 6A freezes) | `OMP/OPENBLAS/MKL=2`, C++ verifier `-pthread` 2 threads |
| **Track 6B-1** | `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD6/`, `attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_stage6_bridge.sh`, `.lake/build/lib/lean/PerdewSunSchurPSD6/` | Shared `build_queue.sh` (`CRNT_BUILD_SLOTS=8`), internal cap `≤ 4` concurrent Lean workers, `CRNT_LEAN_THREADS=2` |
| **Track 6B-2** | `attempts/Conjectures/W4_PerdewSunNewTools/stage6_track_6b2_lean_1100/`, `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD6Cert/`, `attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_stage6_cert.sh`, `.lake/build/lib/lean/PerdewSunSchurPSD6Cert/` | Shared `build_queue.sh` (`CRNT_BUILD_SLOTS=8`), `CRNT_LEAN_THREADS=2` |
| **Track 6C** *(strictly after 6A/6B freeze & sign-off)* | `attempts/Conjectures/W4_PerdewSunNewTools/paper/`, `attempts/Conjectures/W4_PerdewSunNewTools/REPORT.md`, `attempts/Conjectures/W4_PerdewSunNewTools/stage6_track_6a_break_0867/ANALYSIS.md` | 1 process (`$TECTONIC_BIN`, `/usr/bin/python3 -B`) |

---

## 3. Track 6A: Certifying M1 Strictly Below Exact `0.867` + Probing M1 Infimum

### 3.1 Exact Mathematical Targets, Priority, & Unified Verdict Enum
1. **Exact Perdew–Sun (2022) Eq. (34) / Crisostomo et al. (2023) Eq. (36) Decimal Threshold (`0.867`)**:
   $$C_{0.867} := 0.867 \cdot 2^{1/3} = 1.092351550258855033853171596510\ldots$$
   Exact integer cubic decision (zero floating-point rounding):
   $$1000^3 \cdot \texttt{upper\_exact}^3 < 2 \cdot 867^3 = \mathbf{1{,}303{,}428{,}726} \iff \texttt{cube\_sign\_0867} = -1.$$
2. **Simultaneous `1.174 C_Dirac` Threshold (`C_PS`)**:
   Exact 32-term Machin-$\pi$ rational cubic decision: `cube_sign_1174 = -1`, $F_x = C_{\mathrm{cert}} / C_{\mathrm{Dirac}} < 1.174$, AND unpolarized constant $C_{\mathrm{cert}} / 2^{1/3} < 0.867$.
3. **Hard Floor vs. Aspiration (Explicit Precedence)**:
   - **Binding Acceptance Floor**: `cube_sign_0867 = -1` (i.e. $C_{\mathrm{cert}} < C_{0.867}$, with Step 340 `1.092336019893` as fallback floor if it passes BOTH conservative and standard covers, and Step 354 `1.092312879265` or better as primary candidate).
   - **Non-Binding Aspiration**: $C_{\mathrm{cert}} \le 1.09230$ (margin $\ge 5 \times 10^{-5}$ below $C_{0.867}$). Failure to reach `1.09230` does NOT fail Track 6A so long as the binding floor passes both covers and all audits.
4. **Unified Verdict Enum & Terminal Fallback**:
   - `M1_CERTIFIED_BELOW_0867`: BOTH `--conservative` and `--standard` C++17 directed-rounding covers PASS on `record_cert_0867.json`, `cube_sign_0867 = -1`, `cube_sign_1174 = -1`, ISA/symbol audit passes, 192-bit `Arb` audit passes with 0 violations/0 unresolved, 3/3 negative rejections pass with explicit positive-residual diagnostics, and `bash replay.sh verify` exits `0`.
   - `M1_0867_NOT_CERTIFIED_RETAIN_1174`: Terminal fallback if `--conservative` fails on ALL `0.867` candidates (including Step 354 and Step 340). In this state, `summary.json` records exact diagnostic failure reasons and designates Stage 5's locked `1.092406402060` (`F_x < 1.174`) as the retained certified record; `replay.sh verify` verifies the recorded fallback diagnostic self-contained within `stage6_track_6a_break_0867/` (see §3.2(5)), while Stage 5's untouched baseline is verified at the outer Stage 6 acceptance gate (§8.1).

### 3.2 Execution, ISA Audit, & Standalone Replay Contract
1. **Budgeted Dual Continuation from Probe 6A-0 Step 365**:
   - Resume `blend` (`lazy`, `real_psd_block_size = 3`, `E2(26)+E4(31)+Y(14)+E6(36)`, `omega ∈ [0, 48]` step `0.125`, export cap `omega <= 30`, Nesterov–Todd solver, fixed dyadic rates `rates_p`/`rates_y`, `slowest_contact = -1/262144`) from `stage6_probe_6a0_break_0867/.work/blend/priced.npz` (step 365, $C_{\text{train}} = 1.092279776531$) for a capped push of up to +60–80 steps (≤ 20 min CPU wall clock) to map M1 dual convergence toward $C_1$.
   - Copy `stage5_track_5a_push/verify_m1_laguerre.cpp` (containing Stage 5B's `tail_slab` A0 fix) into `stage6_track_6a_break_0867/verify_m1_laguerre.cpp` and verify byte equality via `cmp -s` (document any diff explicitly if a bug fix is ever required).
2. **Compilation & Exact Verifiable ISA / Symbol Audit**:
   - Compile with `g++ -O3 -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off -pthread verify_m1_laguerre.cpp -o "$BIN"`.
   - Audit compiled binary via BOTH full-mnemonic `objdump -d` AND imported-symbol `nm -u` / `readelf -Ws`:
     * **Forbidden (must be 0)**:
       - FMA instructions (`vfmadd*`, `vfmsub*`, `vfnmadd*`, `vfnmsub*`);
       - x87 floating-point / control instructions (`finit`, `fninit`, `fclex`, `fnclex`, `fld*`, `fst*`, `fnst*`, `fild*`, `fist*`, `fbld`, `fbstp`, `fadd*`, `fsub*`, `fmul*`, `fdiv*`, `fiadd`, `fisub*`, `fimul`, `fidiv*`, `fxch`, `fxtract`, `fcom*`, `fucom*`, `fcomi*`, `fucomi*`, `ftst`, `fxam`, `fabs`, `fchs`, `fsqrt`, `fsin`, `fcos`, `fsincos`, `fptan`, `fpatan`, `f2xm1`, `fyl2x*`, `fscale`, `fprem*`, `frndint`, `fcmov*`, `ffree*`, `fincstp`, `fdecstp`, `fnop`, `fsave`, `fnsave`, `frstor`, `fwait`);
       - ANY imported external transcendental or external `sqrt` symbol (`exp`, `exp2`, `expm1`, `log`, `log2`, `log1p`, `sin`, `cos`, `tan`, `sincos`, `pow`, `sqrt`, `cbrt`, `atan*`, `asin*`, `acos*`, `hypot`).
     * **Explicitly Allowed**: hardware IEEE-754 SSE2 `sqrtsd` (`FE_UPWARD`-respecting) and non-transcendental C99/libm IEEE/FP-env helpers (`frexp`, `ldexp`, `nearbyint`, `nextafter`, `fegetround`, `fesetround`, **`fetestexcept`**, plus standard compiler integer/C++ runtime helpers). Record exact counts and full imported-symbol list in `summary.json`.
3. **Complete Continuum & 192-bit `Arb` Verification**:
   - Both `--conservative` AND `--standard` covers PASS on `record_cert_0867.json` (recording leaf counts, wall times, `tail_slab` `max_ratio_upper`, `min_margin_lower`, greatest cutoff, small-scale floor, direct tail ratio).
   - 192-bit `Arb` independent audit (`audit_0867.py`):
     * Recompute `c0`, `upper_exact`, `cube_sign_0867` (against exact `2 * 867^3 = 1303428726`), `cube_sign_1174` (32-term Machin $\pi$), $C_{\mathrm{cert}} / 2^{1/3}$ interval, and $F_x$ interval directly from raw exact rational JSON;
     * Verify every block is exact Hermitian PSD ($H = V^* V$) and verify `slowest_rate = 1/256` and exact `slowest_coefficient`;
     * Verify `20/20` Fourier/Hankel Laguerre identities (`d,e <= 6`, `d+e <= 12`, `zero_excluded = 0`);
     * Verify `9` extreme corners (`theta ∈ {1e-30, 1e-18, 1e-10}`, `u ∈ {128, 1024, 4096}`);
     * **Conservative Marginal Subcell Audit (Bounded Budget)**: Extract the worst-margin leaf per band directly from the **`--conservative`** cover log (`4 × 16 = 64` subcells per band, bounded at `≤ 4,096` subcells / `≤ 120 s` CPU), verify `positive_violations = 0` and `unresolved = 0`, and explicitly record `source = "conservative"`, `bands`, `total_subcells`, and the exact `accepted_by_shift` distribution (`shift = 0` full-subcell vs `shift = 28`).
   - **3/3 Negative Perturbation Rejections (JSON -> `protocol()` Stdin + Strict Diagnostic Check)**:
     * Because the verbatim byte-identical `verify_m1_laguerre.cpp` (`cmp -s`) reads the numeric stdin protocol rather than raw JSON, `audit_0867.py` includes a self-contained port of `protocol()` (from `certify_laguerre.py:74–119`, zero runtime imports outside `stage6_track_6a_break_0867/`), generates three perturbed JSON files (`neg_interior.json`, `neg_extreme.json`, `neg_oscillatory.json`) inside the isolated temp directory from `record_cert_0867.json`, encodes each via `protocol()` into `verify_m1_laguerre`'s stdin, and asserts BOTH a **specific positive-residual rejection diagnostic message** from C++17 (NOT an arbitrary crash/parse/non-zero exit!) AND a certified **strictly positive residual lower bound** in 192-bit `Arb`.
4. **Primal Lower-Bound Honesty**:
   - Include a self-contained replay (`primal_shell.py`) of the 192-bit `Arb` full-spectrum primal shell lower bound (`1.091817185786182128324740077191959173`), explicitly noting that its `cube_test_sign = -1` tests against $C_{\mathrm{PS}}$ (NOT $C_1$!) and recording `primal_above_C1_established = false` unless an independent full-spectrum Arb-certified primal strictly exceeds $C_1$.
5. **Self-Contained `replay.sh verify` Contract (Decoupled Success vs. Fallback Modes)**:
   - Strictly separate offline search scripts (`price.py`, `candidate.py`) from standalone verification (`verify_m1_laguerre.cpp`, `audit_0867.py`, `record_cert_0867.json`, `primal_shell.py`, `replay.sh`, `summary.json`, plus `failed_candidates/*.json` if fallback occurs).
   - `bash replay.sh verify` runs exclusively inside a fresh `mktemp -d` directory using ONLY files inside `stage6_track_6a_break_0867/` (zero runtime reads from `stage6_probe_*` or `stage5_*`):
     * When `summary.json .verdict == "M1_CERTIFIED_BELOW_0867"`: compiles `verify_m1_laguerre.cpp`, enforces ISA/symbol audit, encodes `record_cert_0867.json` via `protocol()` to run BOTH `--conservative` and `--standard` covers, runs `audit_0867.py` (Arb + 3/3 `protocol()`-encoded negative-perturbation positive-residual rejections + `primal_shell.py`), and mechanically diffs ALL non-timing mathematical fields against `summary.json`. ANY discrepancy or audit failure exits non-zero!
     * When `summary.json .verdict == "M1_0867_NOT_CERTIFIED_RETAIN_1174"`: ALL tested `< C_0867` candidates (explicitly including Step 340, Step 354, and any pushed candidate) are saved under `stage6_track_6a_break_0867/failed_candidates/`; `replay.sh verify` compiles `verify_m1_laguerre.cpp`, enforces ISA/symbol audit, encodes and replays **EVERY saved candidate** through `--conservative` inside the temp directory plus `primal_shell.py` to confirm ALL candidates fail as recorded in `summary.json`, and exits `0` ONLY if every candidate failure and diagnostic field matches (never invoking `stage5_*`; Stage 5 baseline preservation is enforced externally by §8.1). Any other unexpected verdict or mismatch exits non-zero.

---

## 4. Track 6B-1: Pure Lean 4.34.1 Continuous-Analysis Bridge (`PerdewSunSchurPSD6`)

### 4.1 Scope, Blueprint Corrections, & Honest Boundary Disclosure
- **Source Directory**: `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD6/` (namespace `PerdewSunSchurPSD6`).
- **Objective**: Formally prove in pure Lean 4.34.1 (standard 3 axioms only, ZERO `native_decide`/`ofReduceBool`/`sorry`) the complete continuous-analysis bridge for the Stage 5/6 **complex Hermitian degree-12 Laguerre–Mellin + Yukawa + isolated negative slowest-ray contact + `tail_slab` + `SmallScale` + degree-16 Chebyshev–Lobatto DCT-I** certificate framework.
- **Explicit Corrections Superseding `BRIDGE_BLUEPRINT.md`**:
  1. **`S6SlowRay` arithmetic & structure**: The isolated negative contact comes from two **column** entries of the same rank-1 row (`v0 = 1/32768`, `v1 = -1/8`), giving exact off-diagonal product `v0 * star v1 = -(1/262144 : ℂ)` (NOT `(-2)^(-18)`, which is positive!) and diagonal cost `‖v0‖² = 1/1073741824 = 2^{-30}`. `yukawaPhi` is decreasing on `[0, ∞)`, so prove **`yukawaPhi_antitoneOn : AntitoneOn yukawaPhi (Set.Ici 0)`** (NOT `MonotoneOn`!).
  2. **`S6TruncationSet` contact bound**: Follow `M1ContactBridge.lean:1056–1103` — keep the heat kernel `heat ε ‖x - y‖` and exchange hole `P(x,y) ≤ ρ(x)ρ(y) = a³ b³` to prove **`P(x,y) / (a * b) ≤ a² * b² ≤ (a⁴ + b⁴) / 2`**, then integrate with unit heat-kernel mass `∫ heat ε = 1` (NEVER claim `1/(ab) ≤ (a⁴+b⁴)/2`!).
  3. **`S6HankelPair` confluent `p = q`**: REMOVE `p ≠ q ∨ d*e = 0`! Prove `hermite_pair_fourier` for ALL `p > 0, q > 0` and ALL `d + e ≤ 12`, including equal widths `p = q` (`s = p/2`, weight `2^{-(d+e)}`), which necessarily occur at $\theta = 1$.
  4. **`S6YukawaUniform` confluent double pole (`a = b`)**: Reuse `M1ContactBridge.lean:384, 489–527`'s public Fourier and dominated-convergence theorems directly where public; prove the exact diagonal resolvent identity including the squared parameter and prefactor (`a^3 / (8π) * exp(-a ‖w‖)`), with complex-weight dominating functions including coefficient moduli `‖c‖`.
  5. **`S6ChebyshevLobatto` exact DCT-I remainder, named constants, & analytic envelope `M`**: Match `stage5_track_5a_push/verify_m1_laguerre.cpp:769–774, 817, 888` literally via named definitions:
     - `s6DctTAxis : ℚ := 4`, `s6DctKuStd : ℕ := 24`, `s6DctKuCons : ℕ := 136`, `s6DctPower : ℕ := 17`, `s6DctNodeCoeff : ℚ := 2`;
     - Radii `r_t = a / 2`, `r_u(cons) = max(r_0, c / 4)`, `r_u(std) = max(r_0, c / 2)`;
     - Exact remainder function:
       $$4 M \left(\frac{w_t}{4 r_t}\right)^{17} + K M \left(\frac{w_u}{4 r_u}\right)^{17} + 2\sqrt{\sum_{i,j} \varepsilon_{ij}^2}$$
       (`K = 136` conservative, `K = 24` standard), proving the **full-subbox interpolating polynomial upper bound** (generalized over analytic `F` in `S6ChebyshevLobatto`, then instantiated on `residual` in `S6CompactInterior` together with the proved constant-plus-linear complex-strip analytic envelope bound `M = env.constant + env.linear * (u_hi + r_u)`, affine hat subtraction, Bernstein/Chebyshev-interval enclosure, and node uncertainty — NEVER `sup(nodes) + eps`!).
  6. **Profile normalization & zero vacuous hypotheses**: Fix the profile relation explicitly as **$g(u) = h(u)/u$**, so the objective integral is $4\pi \int_0^\infty u^2 g(u)\,\mathrm{d}u = 4\pi \int_0^\infty u\,h(u)\,\mathrm{d}u$. Remove `ReducedOK` (`hred`) completely from `S6Assembly`, forbid circular `hmajor`/`hbook` hypotheses assuming the conclusion, make `DirectTailNegative` an explicit checkable conjunct of `TailOK`, and prove the reduced slice inequality on $(0,1] \times (0,\infty)$ directly from (`CompactInteriorOK`, `TailOK`, `SmallScaleOK`)!
- **Exact Lean vs. Paper-Level Scope Boundary**:
  - **Proved inside Lean 4 (`S6TruncationSet` + `S6Assembly`)**: Re-prove the finite-rank spatial-scale truncation exhaustion $S_n \uparrow \{\rho > 0\}$ (`cut_estimate`, `cut_inclusion`, `cut_lintegral`, which are `private` in `M1ContactBridge.lean:1458–1645`) inside `PerdewSunSchurPSD6` so `S6Assembly` passes rigorously from the truncated contact inequality on `mellinTruncation γ n` to the full-space theorems `global_exchange_bound` (`FiniteRankRDM N`, `ENNReal` and `Real` when $\rho^{4/3} \in L^1$) and `global_exchange_bound_countable` (`CountableFiniteTraceRDM`, `Summable occ` via `countable_trace_fatou`).
  - **Paper-level step ONLY**: Identifying an abstract locally trace-class contraction $0 \preceq \gamma \preceq I$ on $L^2(\mathbb{R}^3)$ (which need not have finite total trace globally) with the finite-trace `CountableFiniteTraceRDM` model via spatial exhaustion and spectral decomposition.

### 4.2 Corrected Acyclic 14-Module DAG (Every Import Strictly Lower-Numbered, Every Symbol in Scope)
| # | Module | Exact Imports | Core Proved Theorems / Obligations |
|---|---|---|---|
| 1 | `S6Phase` | `PerdewSunSchurPSD.M1MellinAPI` | `phase ω t := Complex.exp ((ω * Real.log t : ℝ) * Complex.I)` (NO `Complex.cpow_def_of_pos`); `phase_zero`, `phase_re`, `phase_im`, `phase_mul`, `phase_reciprocal`, `phase_norm`, `gaussMode_complex` |
| 2 | `S6Laguerre` | `PerdewSunSchurPSD.M1ContactBridge` | `lag : ℕ → ℝ[X]` (`d! L_d^{(1/2)}`) for ALL `d : ℕ`; `lag_step`, `lag_hasDerivAt`, `lag_deg`, `lag_compat` (`d ≤ 4`), `lag_coeff_bound`, `lagAbs`, `lag_eval_abs_le`, `lagAbs_decay` (`x ≥ 2d+1`) |
| 3 | `S6ComplexGram` | `S6Phase`, `S6Laguerre` | `CBlock`, `H = V^* V`, `herm_gram`, `psd_gram`, **`cBlock_symm`** (first, via `phase_reciprocal + Complex.conj_re`), `cBlock_scale` (re-proving the 2 private real scaling lemmas), `c0C`, `c0C_nonneg`, AND full degree-12 `residual` definition using `S6Laguerre.lag` |
| 4 | `S6SlowRay` | `S6ComplexGram` | Rank-1 row with columns `v0 = 1/32768`, `v1 = -1/8`; `slowRay_contact : v0 * star v1 = -(1/262144 : ℂ)`; `slowRay_diag_cost : ‖v0‖² = 2^{-30}`; `yukawaPhi_le_one`; **`yukawaPhi_antitoneOn`**; `slowRay_dominates` (`u ≥ U`) |
| 5 | `S6ComplexSchur` | `S6ComplexGram`, `PerdewSunSchurPSD.M1ContactBridge` | Complex **damped** Schur–PSD pairing (`complex_damped_psd_on_truncation` on `mellinTruncation γ n` via `SchurPSDDuality.schur_psd_integral_nonneg`) + `real_of_complex_reduction` |
| 6 | `S6GaussianMoment` | `S6Laguerre` | `gauss_int`, `gaussMoment`, `gaussMoment_deriv`, `gaussian_moment_cos` for arbitrary `d : ℕ` (re-proving needed `private` lemmas from `M1ContactBridge`) |
| 7 | `S6HankelPair` | `S6GaussianMoment` | Reciprocal-Gaussian convolution -> `hermite_fourier_six` (`d ≤ 6`) and `hermite_pair_fourier` (ALL `p, q > 0`, ALL `d + e ≤ 12`, **including confluent `p = q`** with `s = p/2`, weight `2^{-(d+e)}`) + complex-amplitude versions |
| 8 | `S6TruncationSet` | `S6ComplexSchur` | `S_n` bookkeeping, `contact_amgm_hole : P/(a*b) ≤ a^2*b^2 ≤ (a^4+b^4)/2`, `heat_mass`, `contact_uniform` (`+ c0C * ∫_{S_n} ρ^{4/3}`), AND finite-rank truncation exhaustion helpers (`cut_estimate`, `cut_inclusion`, `cut_lintegral` re-proved for `S_n ↑ {ρ > 0}`) |
| 9 | `S6YukawaUniform` | `S6TruncationSet`, `S6HankelPair` | Uniform-in-$\varepsilon \in (0,1]$ Newton domination in $L^1(S_n \times S_n)$; `yukawa_single_limit`; `yukawa_pair_limit_offdiag` ($a < b$); **`yukawa_pair_limit_diag`** ($a = b$ double pole, exact prefactor `a^3/(8π)`); complex-weighted dominated convergence (reusing public `M1ContactBridge` lemmas where available) |
| 10 | `S6TailSlab` | `S6Laguerre`, `S6ComplexGram`, `S6SlowRay` | Decidable/checkable `DirectTailNegative` + `TailOK` (as explicit conjunct!) -> `tailSlab_sound`: `a > 0` explicit `A₀/t`, `a = 0` absorption, `residual ≤ 0` for `u ≥ U_slab` (ZERO circular `hbook` hypothesis!) |
| 11 | `S6SmallScale` | `S6Laguerre`, `S6GaussianMoment`, `S6ComplexGram`, `S6SlowRay` | Decidable/checkable `SmallScaleOK` -> `smallScale_sound`: `residual ≤ 0` on `(0, t₀] × (0, U]` via `lagAbs_decay`, $(s/p)^d \le 1$, `yukawaPhi_antitoneOn` (ZERO circular `hmajor` hypothesis!) |
| 12 | `S6ChebyshevLobatto` | `S6Laguerre` | Generic 2D degree-16 tensor DCT-I nodal bound + **full-subbox interpolating polynomial enclosure** with named definitions `s6DctTAxis := 4`, `s6DctKuCons := 136`, `s6DctKuStd := 24`, `s6DctPower := 17`, `s6DctNodeCoeff := 2`, mode-dependent radii `r_t = a/2`, `r_u = max(r_0, c/4 | c/2)`, `s6DctRemainder`, and definitional `rfl` lemmas (NO `Polynomial.Chebyshev.mul_T`) |
| 13 | `S6CompactInterior` | `S6ChebyshevLobatto`, `S6TailSlab`, `S6SmallScale` | Pure `Rat` `S6Box`, `S6RatSpec`, `replayBox`, `replayTree`, `replaySlabs`, decidable `CompactInteriorOK` checking EVERY leaf `replayBox ≤ 0`, parameter consistency, non-empty intervals, per-slab actual cutoff `U_slab`, and gapless tiling; analytic strip-envelope `M = env.constant + env.linear * (u_hi + r_u)` proof for `residual` + affine hat subtraction -> `compactInterior_sound`; **non-vacuous kernel-checked micro-instance** `microSpec` passing actual numerical `CompactInteriorOK`, `TailOK`, `SmallScaleOK` via `decide +kernel` |
| 14 | `S6Assembly` | `S6CompactInterior`, `S6YukawaUniform`, `S6ComplexSchur`, `S6SlowRay` | Proves undamped `complex_contact_psd_on_truncation`, derives the full reduced slice inequality on $(0,1]\times(0,\infty)$ (NO `hred` hypothesis!), passes through `S_n ↑ {ρ > 0}` to prove `global_exchange_bound` (`FiniteRankRDM N`, `ENNReal` & `Real` with objective `α + c0C + 4π ∫ u h(u) du`), `global_exchange_bound_countable` (`CountableFiniteTraceRDM`), AND instantiates `global_exchange_bound` on `microSpec` end-to-end! |

### 4.3 Mathlib 4.34.1 Inventory & Audit Script (`lean/verify_stage6_bridge.sh`)
- **Confirmed Absent in Mathlib 4.34.1**: `Complex.cpow_def_of_pos`, `IsCompact.exists_forall_le` (use `IsCompact.exists_isMinOn` / `IsCompact.exists_forall_le'`), `Polynomial.Chebyshev.mul_T`, `Real.Gamma_natCast` (`Polynomial.taylor_eval` exists at `Mathlib/Algebra/Polynomial/Taylor.lean:160`).
- **`lean/verify_stage6_bridge.sh`** checks:
  1. Recursive discovery of all `.lean` files in `lean/PerdewSunSchurPSD6/` (zero unregistered files);
  2. Freshness of `.olean`s, upstream dependency timestamps, lexical forbidden-construct scan (including `Lean.trustCompiler`);
  3. **Falsifiable Named-Declaration DCT Parity Check**: extracts and matches the exact named declaration lines (`s6DctTAxis := 4`, `s6DctKuCons := 136`, `s6DctKuStd := 24`, `s6DctPower := 17`, `s6DctNodeCoeff := 2`, radii `a / 2` and `c / 4` vs `c / 2`, and `s6DctRemainder`) in `S6ChebyshevLobatto.lean` against `stage5_track_5a_push/verify_m1_laguerre.cpp:769–774, 817`, AND audits their `rfl`/definitional theorems (`s6DctTAxis_eq`, `s6DctKuCons_eq`, `s6DctKuStd_eq`, `s6DctPower_eq`, `s6DctRemainder_cons`, `s6DctRemainder_std`) via `scripts/verify_axioms.sh`!
  4. Exact public theorem counts and `./scripts/verify_axioms.sh` on EVERY public theorem (`⊆ {propext, Classical.choice, Quot.sound}`);
  5. Recorded per-module wall time and sampled peak `RssAnon < 4 GiB` in `lean/PerdewSunSchurPSD6/BUILD_METRICS.json` and `lean/PerdewSunSchurPSD6/STAGE6_BRIDGE_AUDIT.log`;
  6. Baseline immutability check per §1.1 (`--log "$BASELINE_TMP/verify_all_baseline.log"` + `git diff --exit-code 1d9ba43c086435671125f7d092ada29fff314f7b -- ...`).

---

## 5. Track 6B-2: First Unconditional End-to-End Pure-Lean 4.34.1 Theorem Below `1.100`

### 5.1 Scientific Goal, Exact Statements, & Hard Resource Caps
- **Target Theorem Family (Unconditional, Pure Lean 4.34.1 Kernel, ZERO `native_decide`, ZERO `ofReduceBool`, ZERO `InteriorBound` Hypothesis)**:
  - **Tier 1 (Primary Target — `< 1.100`)**: Witness `e40_210s60rk25pad` (`C = 1.0998994056123017 < 10999/10000 < 11/10`), using exact rational constant **`10999/10000`** matching `M1IntSoundness.lean:138–140`'s `exact_target` (optionally tightened to `1099899405613/10^12` ONLY if Lean proves exact rational `upper_exact ≤ 1099899405613/10^12`; otherwise retain `10999/10000`, which already guarantees `< 11/10`!):
    * Unconditional global inequality (valid for ALL `FiniteRankRDM N` and ALL `CountableFiniteTraceRDM`, including zero-occupation and infinite-moment states):
      $$-E_x[\gamma] \le \frac{10999}{10000} \int_{\mathbb{R}^3}\rho(x)^{4/3}\,\mathrm{d}x$$
    * Separate constant strictness theorem: `(10999 / 10000 : ℝ) < 11 / 10`;
    * Strict energy corollary (explicitly requiring `0 < ∫ ρ^{4/3}` AND `Integrable (ρ^{4/3})`): `-E_x[γ] < (11/10) * ∫ ρ^{4/3}`.
  - **Hard Caps (ALL FOUR mandatory for any tier to pass)**:
    1. End-to-end 8-slot wall clock (INCLUDING `ProtoReroot`, all data shards, all soundness/assembly modules, queue wait, and full axiom audit): **`<= 9,000 s` (`2.5 h`)**;
    2. Total `.olean` size across `PerdewSunSchurPSD6Cert/`: **`<= 2.0 GiB`**;
    3. Single Lean process peak `RssAnon` (measured on EVERY module including Mathlib soundness & `ProtoReroot`!): **`< 4 GiB`**;
    4. Total committed `.lean` source size in `lean/PerdewSunSchurPSD6Cert/`: **`<= 100 MiB`**.

### 5.2 Gated 3-Phase Execution Protocol & Complete Tier Ladder
- **Phase 0 — Per-Tier Representative End-to-End Micro-Benchmark Gate (≤ 30 min, `stage6_track_6b2_lean_1100/PHASE0_GATE.json`)**:
  - **Dynamic Per-Tier Sample Selection & Witness Binding**: Whenever Phase 0 evaluates a candidate tier (Tier 1A `d=6`, Tier 1B `d=8`, Tier 2, or Tier 3), it MUST bind that tier's own `MellinCertSpec`, profile heights (noting Tier 2/3 use distinct profile heights per `stage4_track_4a1_lean_hermite/cover.py:188`), exact `budget_ok` proof, regenerated real `AnchorCore` exp bounds (fixing Probe 6B-0's 184/186 anchor miss, covering `z ≥ 32` `z/16` reduction & 16th-power reconstruction, half-widths, denominators, `(s/π)^{3/2}`, and outer coefficients; pinning exact unique anchor count vs `1.0999_d6.json`'s `45,780` raw center exps), and dynamically selected representative panels from THAT tier's actual cover:
    * Tier 1A (`d=6`): 8 stratified Taylor centers `[160, 481, 802, 1132, 1452, 1783, 2118, 2454]` + heaviest Taylor panel `#2079` (`1,089` leaves) + direct batch + `u = 0`-touching Taylor panel;
    * Tier 1B (`d=8`): 8 dynamically stratified `d=8` Taylor centers + heaviest `d=8` Taylor panel `#1336` (`1,175` leaves) + direct batch + `u = 0`-touching Taylor panel;
    * Tier 2 / Tier 3: 8 dynamically stratified Taylor centers + that tier's actual heaviest Taylor panel + direct batch + `u = 0`-touching Taylor panel.
  - **Mandatory Phase 0 Measurements & Explicit 4-Cap Extrapolation Formula**:
    * Measure pure-`Init` on-the-fly 2D truncated-jet + whole-box analytic `(d+1)`-th mixed-derivative remainder (`Jet2DCore.lean`), regenerated anchors, direct batch, `ProtoReroot` + `SoundJet` + `SoundBernstein` (recording live `/proc/<pid>/status` peak `RssAnon`), AND a real 8-slot `scripts/build_queue.sh` parallel shard build!
    * Compute and record in `PHASE0_GATE.json` ALL FOUR explicit full-build projections and remaining headroom (where `N_anchors` / `N_tiles` are the active tier's total unique anchors / Taylor panels, `U_a` / `U_t` are the exact units packed per anchor / tile shard file, `t_a` / `t_t` are the measured single-shard compile wall times, and `k ∈ {anchors, tiles, direct}`):
      - `wall_8slot_proj = proto_reroot_s + soundness_s + ceil(ceil(N_anchors / U_a) / 8)*t_a + ceil(ceil(N_tiles / U_t) / 8)*t_t + direct_s + assembly_s + audit_s <= 9,000 s`
      - `olean_proj = proto_olean + soundness_olean + sum(ceil(N_k / U_k)*olean_k) + assembly_olean <= 2.0 GiB` (printing exact remaining bytes to `2.0 GiB`!)
      - `source_proj = proto_src + soundness_src + sum(ceil(N_k / U_k)*src_k) + assembly_src <= 100 MiB`
      - `max_rss_anon_measured = max(all Phase 0 modules incl. ProtoReroot & SoundJet) < 4 GiB`
  - **Explicit Tier & Fallback Ladder (Triggered by ANY cap exceedance OR proof failure)**:
    1. **Tier 1A (`10999/10000 < 11/10`, `d=6`, `2,567` Taylor / `400` direct / `11,903` leaves)** via on-the-fly 2D jet -> if all 4 caps & soundness checks pass, execute Phase 1 at Tier 1A!
    2. **Tier 1B (`10999/10000 < 11/10`, `d=8`, `1,750` Taylor / `398` direct / `8,910` leaves + explicit 9th-order mixed-derivative remainder proof!)** or compact slack-quantized `d=6` -> if Tier 1A misses any cap or proof obligation and Tier 1B passes all 4 caps, execute Phase 1 at Tier 1B!
    3. **Tier 2 (`budget_exact ≤ 110495/100000 < 1105/1000 = 1.105`, witness `1.104948405612…`)** -> re-run Phase 0 with Tier 2's own `MellinCertSpec`, profile, `budget_ok`, and dynamic samples; if all 4 caps pass, prove unconditional non-strict `-E_x[γ] ≤ (110495/100000) ∫ ρ^{4/3}`, separate constant strictness `(110495/100000 : ℝ) < 1105/1000`, and finite-positive-moment strict corollary `-E_x[γ] < (1105/1000) ∫ ρ^{4/3}` (explicitly NOT `< 1.100`!).
    4. **Tier 3 (`budget_exact ≤ 11149/10000 < 1115/1000 = 1.115`, witness `1.114848405612…`)** -> re-run Phase 0 with Tier 3's own `MellinCertSpec`, profile, `budget_ok`, and dynamic samples; if all 4 caps pass, prove unconditional non-strict `-E_x[γ] ≤ (11149/10000) ∫ ρ^{4/3}`, separate constant strictness `(11149/10000 : ℝ) < 1115/1000`, and finite-positive-moment strict corollary `-E_x[γ] < (1115/1000) ∫ ρ^{4/3}` (explicitly NOT `< 1.100`!).
    5. **Terminal Fallback (`FALLBACK_RETAINED`)**: If all tiers fail any hard cap or proof obligation, place ZERO partial/conditional theorems in `lean/PerdewSunSchurPSD6Cert/`, preserve Stage 4's pure-Lean record `1.141033081649` intact, and report the measured Phase 0 bottlenecks honestly in `stage6_track_6b2_lean_1100/summary.json`, `REPORT.md`, and `paper/main.tex`!

- **Phase 1 — Complete Unconditional Real-to-Integer Soundness, `ProtoReroot`, & Full Shard Build**:
  - **Step 1A (`ProtoReroot`)**: Port only the needed verified modules from `stage5_track_5c_lean_1100/proto/` into `lean/PerdewSunSchurPSD6Cert/` under namespace `PerdewSunSchurPSD6Cert` (rewriting bare imports to `PerdewSunSchurPSD6Cert.*`, zero edits to `stage5_track_5c_lean_1100/proto/`), measuring wall clock and peak `RssAnon` inside the `9,000 s` / `< 4 GiB` budget.
  - **Step 1B (Full Real-to-Integer Soundness Chain — ZERO Unproved Oracles)**:
    1. `SoundAnchor.lean`: Soundness of `AnchorCore` directed-squaring chains, `z ≥ 32` `z/16` reduction + 16th-power reconstruction, `(s/π)^{3/2}`, and outer prefactors;
    2. `SoundJet.lean`: Exact Gram-to-jet identity from `CertSpec`, **whole-box** `(d+1)`-th mixed-derivative analytic majorant proved inside Lean (7th-order for `d=6`, 9th-order for `d=8`), factorial normalization, total coefficient-rounding error budget, AND **one-sided upper-envelope inequality** replacing `M1IntSoundness.lean:94–105`'s exact equality `he`;
    3. `SoundBernstein.lean`: Exact packed-Bernstein carry-guard & sign-mask soundness (`256`-bit lanes, explicit no-overflow invariant) + two-hat piecewise-linear profile floor (including all interior knots);
    4. `SoundDirect.lean` & `SoundTiling.lean`: Soundness of all direct leaves intersecting the interior, explicit domain restriction from cover `[2^{-32}, 1] × [0, 64]` to `InteriorBound` `(2^{-30}, 1] × (2^{-48}, 58)` (explicitly handling all `u = 0`-touching Taylor panels of the active tier's cover — dynamically enumerated: 7 in Tier 1A `d=6`, 6 in Tier 2/3 `d=6/8` — and positive-path conditions, with exterior cells covered by `near_origin`/`outer_radial`/`outer_scale`), and gapless 2D box tiling completeness;
    5. `M1CertFinal.lean`: Unconditional assembly into `M1ContactBridge.m1_mellin_contact_bound_ennreal` & `m1_mellin_contact_bound_countable_trace` -> proving the achieved tier's non-strict global theorems (`_finite` & `_countable`), separate constant strictness theorem (`budget_rat < target_rat`), and finite-positive-moment strict energy corollary!
  - **Audit Script (`lean/verify_stage6_cert.sh`)**: Recursively registers ALL `.lean` files (including nested `AnchorShards/` and `TileShards/`), runs lexical forbidden-construct scan (incl. `Lean.trustCompiler`), verifies `.olean` freshness and upstream timestamps, runs `./scripts/verify_axioms.sh` on EVERY public theorem (`⊆ {propext}` on pure-`Init` data shards; `⊆ {propext, Classical.choice, Quot.sound}` on soundness/assembly), verifies all 4 hard caps (`total_source <= 100 MiB`, `total_olean <= 2.0 GiB`, `wall_8slot <= 9,000 s`, peak `RssAnon < 4 GiB`), writes `lean/PerdewSunSchurPSD6Cert/STAGE6_CERT_AUDIT.log`, AND runs the baseline immutability check per §1.1.

- **Phase 2 — Single-Tile Real-Block Panel-Level Analytic Benchmark (Stage 7 Scaling Data)**:
  - After Phase 1 completes (or after Phase 0 if `FALLBACK_RETAINED`), benchmark **1 closed real interior tile** of `tier_1095` (`7 blocks / 62 rows`) using panel-level shared analytic bounds (no per-DCT-node `exp` replay) in `stage6_track_6b2_lean_1100/panel_tile_bench/` and record exact measured single-tile wall clock, `.olean` bytes, `RssAnon`, and extrapolated scaling in `stage6_track_6b2_lean_1100/STAGE6_LEAN_SCALING.json`. Explicitly note that `stage6_probe_6b0_lean_compact_cert/compress.py:121–124` (`def loose()`, line 124) zeros all imaginary parts for `tier_1095`, so this single-tile measurement does NOT cover nonzero complex-phase cross-terms and is NOT an all-density proof!

---

## 6. Track 6C: Paper, Figures, and Technical Report Upgrade

Executed ONLY after Track 6A, Track 6B-1, and Track 6B-2 are frozen and signed off with zero blocking review findings:
1. **Paper Upgrade (`paper/main.tex`, `paper/make_figures.py`, local `paper/main.pdf`)** — independent writer:
   - Update headline results strictly to verified Track 6A verdict (`M1_CERTIFIED_BELOW_0867`: $C \le C_{\mathrm{cert,6A}} < C_{0.867} = 0.867 \cdot 2^{1/3}$, $C/2^{1/3} < 0.867$, $F_x < 1.174$, `cube_sign_0867 = -1`, `cube_sign_1174 = -1`; or retain Stage 5 `1.092406402060` if `M1_0867_NOT_CERTIFIED_RETAIN_1174`), maintaining exact distinction among $C$, $F_x$, and $C/2^{1/3}$.
   - Update Lean formalization section (`Section \ref{sec:lean}`) strictly to verified Track 6B-1 (`PerdewSunSchurPSD6`: 14 additive Lean 4.34.1 continuous-bridge modules) AND verified Track 6B-2 achieved tier (Tier 1 `10999/10000 < 11/10`, or Tier 2 `110495/100000 < 1105/1000`, or Tier 3 `11149/10000 < 1115/1000`, or `FALLBACK_RETAINED` preserving `1.141033081649`), accurately stating non-strict global inequalities (`≤`), separate constant strictness, and finite-positive-moment strict corollaries, while preserving exact theorem/module counts across all verified trees.
   - **Review note (`paper/main.tex:186`)**: Refine `\eqref{eq:schur-psd}` from "as an integral operator on $L^2(\mathbb{R}^3)$" to the exact positive-semidefinite quadratic-form / truncated $L^2(S_n)$ statement matching Appendix A (retaining singular orbitals in the theorem scope while avoiding unbounded $L^2(\mathbb{R}^3)$ integral operators such as $\phi \propto |x|^{-1}\mathbf{1}_{|x|<1}$).
   - Compile cleanly via `$TECTONIC_BIN -X compile --keep-logs main.tex` (`0` errors, `0` Overfull hboxes, `0` undefined citations/`??`, zero internal codes or personal paths); regenerate figures via `/usr/bin/python3 -B make_figures.py`; keep local PDF delivery consistent with root `.gitignore:12`.
2. **Technical Analysis & Master Report (`stage6_track_6a_break_0867/ANALYSIS.md`, `REPORT.md`)** — authored by the same independent writer, strictly matching committed JSON and audit logs.

---

## 7. Final Acceptance & Delivery Checklist
1. Baseline immutability check (§1.1): under `set -euo pipefail`, `bash attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_all.sh --log "$BASELINE_TMP/verify_all_baseline.log"` passes `402/402 across 34 modules`, AND `git diff --exit-code 1d9ba43c086435671125f7d092ada29fff314f7b -- ...` (with quoted glob pathspecs) confirms ZERO diffs across `lean/PerdewSunSchurPSD/`, `lean/verify_all.sh`, `lakefile.toml`, `lean-toolchain`, `scripts/verify_axioms.sh`, `scripts/build_queue.sh`, `m1_all_density`, `m1_beyond`, `m1_cert_10938`, `m1_push_1174`, `m2_ueg`, `m3_n2`, `track_a_proj_wigner`, and `'stage3_*'`–`'stage5_*'`.
2. `bash attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_stage6_bridge.sh` passes 100% across all 14 `PerdewSunSchurPSD6` modules (standard 3 axioms, `RssAnon < 4 GiB`, falsifiable named-declaration DCT parity check `4 / 136 / 24 / 17 / 2` + `rfl` axiom audit, non-vacuous `microSpec` end-to-end instantiation, `STAGE6_BRIDGE_AUDIT.log`).
3. `bash attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_stage6_cert.sh` passes 100% for the verified achieved tier in `PerdewSunSchurPSD6Cert` (Tier 1 `10999/10000 < 11/10`, Tier 2 `110495/100000 < 1105/1000`, or Tier 3 `11149/10000 < 1115/1000`, all 4 hard caps met: `wall_8slot <= 9,000 s`, `total_olean <= 2.0 GiB`, `RssAnon < 4 GiB`, `total_source <= 100 MiB`, data-shard `axioms ⊆ {propext}`, zero `native_decide`/`ofReduceBool`/`Lean.trustCompiler`, `STAGE6_CERT_AUDIT.log`), OR explicitly records `FALLBACK_RETAINED` with zero partial modules.
4. `bash attempts/Conjectures/W4_PerdewSunNewTools/stage6_track_6a_break_0867/replay.sh verify` exits `0` in an isolated temporary directory matching `summary.json` (`M1_CERTIFIED_BELOW_0867` with both covers + ISA/symbol audit incl. `fetestexcept` + bounded conservative Arb audit + 3/3 JSON positive-residual rejections, OR explicit self-contained `M1_0867_NOT_CERTIFIED_RETAIN_1174` fallback).
5. `paper/main.pdf` builds cleanly locally (`0` errors, `0` Overfull, `0` `??`), every JSON file passes strict RFC 8259 check, zero personal paths, clean `git status`, single atomic local commit on `t3/w4-perdew-sun-bound` (**NO `git push`**), and final verified SHA reported to Main Orchestrator.
