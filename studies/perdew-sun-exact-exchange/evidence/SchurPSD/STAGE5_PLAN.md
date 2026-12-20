# W4-1B Stage 5 Execution Plan (`STAGE5_PLAN.md` — Revision 3)

**Date**: 2026-12-13  
**Locked Baseline**: `74689cf7cb66e011b492cf403928fba8d938c4cf` (`t3/w4-perdew-sun-bound`, dual-signed off: Claude Opus 5.5 PASS `0 P0 / 0 P1 / 0 P2`, GPT-6.3-Astra xhigh R3 PASS `0 P0 / 0 P1 / 1 P2`).  
**Baseline Assets (STRICTLY READ-ONLY)**:
- All **31 committed Lean 4.34.1 modules** (375/375 public theorems, `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/*.lean`), `lakefile.toml`, `lean-toolchain`.
- All committed Stage 2/3/4 C++17 verifiers (`m1_cert_10938/verify_m1_mellin.cpp`, `stage4_track_4b1_m1_infimum/verify_extended.cpp`) and all archived Stage 2/3/4 result JSONs.
- Exact baseline constants (NEVER compare against rounded decimals):
  - **Perdew–Sun threshold**: $C_{\mathrm{PS}} = \frac{1174}{1000} C_{\mathrm{Dirac}}$, evaluated via exact two-sided rational $\pi$ bounds (`stage4_track_4b1_m1_infimum/assemble.py:89–94`) OR rigorous `Arb` ball arithmetic on `32 * pi * 1000^3 * r^3 - 81 * 1174^3` (strictly `< 0` iff below $C_{\mathrm{PS}}$, strictly `> 0` iff above $C_{\mathrm{PS}}$; if the rigorous enclosure contains `0`, increase precision or emit `UNDECIDED`).
  - **Stage 4 exact rational continuum upper baseline** (`stage4_track_4b1_m1_infimum/summary.json`):
    $$C_{\mathrm{Stage4}} = \frac{1089990532194506022268754956572329156481010244242615211}{996920996838686904677855295210258432000000000000000000} \quad (\approx 1.0933569817979055, \text{ rounded up } 1.093356981798).$$
  - **Stage 4 exact rational M1 full-spectrum primal lower baseline** (`stage4_track_4b1_m1_infimum/summary.json`, `E_lower_exact`): $\approx 1.091817185786182128$.
  - **Pure Lean 4.34.1 all-density 3D continuum baseline** (`M1MellinCertified.lean:75`, `m1_gaussian_fallback_all_density_ennreal`): $C \le \frac{1141033081649}{1000000000000} = 1.141033081649$.

---

## 1. Empirical Pre-Probe Anchor & R1 Design-Audit Corrections

All four write-disjoint Stage 5 pre-probes ran on the newly deployed toolbox (`$TOOLS/math-cert-venv/bin/python -B`: `python-flint 0.9.0` / Arb, `gmpy2 2.3.2`, `cvxpy 1.9.4`, `clarabel 0.11.1`, `highspy`, `pyscf 2.15.1`, `z3`, `numba 0.68.1`, `scipy 1.18.1`, `sympy 1.14.0`, `mpmath 1.3.0`) and read-only Lean references (`$TOOLS/lean-refs/{leanprover-sos,leancert}`):

| Pre-Probe | Directory | Observed Probe Result + R1 Audit Findings | Revision 2 Architectural Resolution |
|---|---|---|---|
| **5A-0** | `stage5_probe_5a0_m1_clarabel/` | Dual (`E4` dim 31 + `Y` dim 14 + 81 $\omega\in[0,20]$ + `Clarabel` subspace SDP + `HiGHS` pricing) reached finite-grid repaired `1.093222443576` (`min_pricing_eig_E4 = -0.00713`). **Critical R1 audit check**: 192-bit Arb point evaluation of `polished_refined.json` at `θ = 10⁻³⁰, u = 1024, h(u) = 0` found positive reduced residual `+3.564e-79 ± 1.88e-134 > 0` because the slowest unscaled Yukawa contact term decays as `θ²` while price decays as `θ³`. Primal `Clarabel` SDPs fell from `1.091872` (46 coupled $k$) to `1.091270` (97 coupled $k$) with negative spectral eigenvalues (`-0.00643`). | **Enforce slowest unscaled Yukawa contact sign across all Mellin phases during search & quantization**; reuse `verify_extended.cpp:395–476, 684–716` direct/scaled tail & small-scale partition proofs; bound Laguerre oscillation `|L_d^{1/2}(pr²)|e^{-pr²}` (up to deg 12 for E6) past explicit crossover radius; compare via exact rational/cubic tests only. |
| **5B-0** | `stage5_probe_5b0_concentric/` | Localized angular-momentum Schur-PSD ($\sum_{\ell,j} h_{\ell,j}(r)h_{\ell,j}(s)P_\ell(\hat x\cdot\hat y)$) + Bernstein variable price $\mu(x)$ (`all_contractions`, **14/14 physical regression PASS**) dropped all 5 concentric shells (`1.139993–1.202139`) to `1.071562–1.088908` (two quadrature grids). Discovered elementary positive identity $\frac{1}{r+s}-u(r)-u(s)=\frac{(r+s-R)^2}{R^2(r+s)}\ge 0$ ($u(r)=(R-r)/R^2, R=3/4$) giving two-droplet rational upper `1.092010298 < 1092011/1000000 < C_PS` without $Q/G$. | **Match exact Lean interfaces**: `SchurPSDDuality.lean` `FiniteRankRDM` (+ explicit countable-trace extension if stated for all finite-trace contractions), `TwoDropletMoments.lean` `TwoDroplet.Icloud` (prove new `Icloud³` **lower** bound, translated halo self-energy, Newton cross-term, `E[u₋]=13/163840`), `LocalizedAngularDual.lean` via finite-feature Gram PSD + exact Legendre identity using `Polynomial.shiftedLegendre` & `inner ℝ` (zero uninstantiated axioms), and **full `Arb` enclosure** of Lane–Emden ODE/zero/mass/denominator + singularity-free 3-variable positive-part integral! |
| **5C-0** | `stage5_probe_5c0_sos_lean/` | Pure-kernel (`decide +kernel`, zero `native_decide`, zero axioms) `Int` tensor-Bernstein benchmarked at `0.62 s/check` (deg 8) and `1.12 s/check` (deg 10). **R1 audit corrections**: (1) Stage 4 (`common.lean.in:62–73`) already used `Nat @ 2^160` (not `Rat`); Stage 4's timeout came from `1.27M` unique `exp` nodes × 68 squarings + degree-2 forcing `15,816` panels. (2) Stage 4's `1.099840561231` witness is a rank-7 `MellinCertSpec` with non-zero contact `c0 ≈ 0.36364`, so the target theorem is **`PerdewSunSchurPSD.m1_mellin_contact_bound_ennreal`** at **`M1ContactBridge.lean:1628–1633`** (and countable trace at `:1797`), NOT `M1MellinAPI`! (3) `s = θ^{1/3}` does NOT eliminate `(pq s⁶/(p+q s⁶)/π)^{3/2}` or `s²¹ u`. | **Strict Milestone 5C-1 Real-Soundness Gate**: plug into `M1ContactBridge.m1_mellin_contact_bound_ennreal`; prove the **entire real soundness chain** (fixed-point rounding, sqrt & $\pi$ enclosures, signed `exp` remainder, two-hat knot crossing lower bound, Bernstein soundness & dimension, full cover & tails) directly from certificate parameters on Shard 01 (never assuming offline polynomial correctness!); gate full build on **end-to-end** projected wall time (all shards + per-shard imports + real glue/bridge compile) `≤ 45 min`. Keep any fallback prototypes strictly inside `stage5_track_5c_lean_1100/` (zero unregistered `.lean` files in `lean/PerdewSunSchurPSD/`). |
| **5D-0** | `stage5_probe_5d0_pyscf_pilot/` | Calibrated `PySCF 2.15.1` pipeline (`1.5e-14` single Gaussian, `2.3e-6` H `aug-cc-pV5Z`, `2.3e-8` dual-grid spread, 32 pilot states in `13 s`, max `1.0851311`). **R1 audit catches**: (1) `PySCF 2.15.1` lacks `Li/aug-cc-pV5Z` (`BasisNotFoundError`); (2) `H2/aug-cc-pV5Z` has 160 AO (4.88 GiB full ERI tensor); (3) pilot's imaginary `P_I` exchange reused the same `int2e` contraction in both routes and skipped direct check for `nao > 36`; (4) pilot's ring check was float-only. | **Fix all 4**: document exact basis matrix (`Li` uses `aug-cc-pVQZ` + `cc-pV5Z`, no `Li/aug-cc-pV5Z`); use **chunked/MO-basis ERI contraction** for large AO (`nao > 36`, e.g., `H2/aug-cc-pV5Z`); use a **genuinely independent antisymmetric `K` route** (`get_k(..., hermi=0)` / orbital-product Coulomb-exchange vs direct chunked `int2e`) for `P_I` on **100% of verified states**; 60-digit Decimal ring witness check on **100% of genuinely complex states**; strict `GATE_FAILED` precedence & raw/rebuilt exceedance preservation matching Stage 4 `WP-4B-3`. |

---

## 2. Hard Invariants, Resource Budget & Verification Discipline

1. **Zero Regression on Locked Baseline**:
   - `git diff --name-only 74689cf7..HEAD` MUST NOT modify any of the 31 committed `.lean` files, `lakefile.toml`, `lean-toolchain`, `m1_cert_10938/`, or any committed `stage2_*`/`stage3_*`/`stage4_*` files.
   - New Lean modules are strictly additive under `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/`. Any unsuccessful fallback prototype stays strictly inside its `stage5_track_*/` directory (so `verify_all.sh:149` never sees unregistered `.lean` files in `lean/PerdewSunSchurPSD/`).
2. **Pure Kernel, Concurrency & Trust-Base Boundary**:
   - Every new `.lean` module compiles individually via the repository build queue with explicit output:
     `CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2 ./scripts/build_queue.sh lake env lean -DwarningAsError=true -o .lake/build/lib/lean/PerdewSunSchurPSD/<Mod>.olean attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/<Mod>.lean`
     (**NEVER run shared `lake build` concurrently across `WP-5B` and `WP-5C`, and NEVER bypass `./scripts/build_queue.sh`!**).
   - Zero forbidden constructs: `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `constant`, `unsafe`, `partial`, `run_cmd`, `elab`, `elab_rules`, `syntax`, `macro`, `macro_rules`, `ofReduceBool`, `implemented_by`, `@[extern]`.
   - Transitive axioms strictly `⊆ [propext, Classical.choice, Quot.sound]` (data-only `decide +kernel` shards target `[]` empty axioms).
   - External Python/C++ tools (`Clarabel`, `HiGHS`, `flint`/Arb, `PySCF`) are strictly untrusted certificate generators (for Lean tracks) or explicitly labeled external directed-rounding / Arb interval verifiers — never admitted into the Lean trust base.
3. **Compute & RAM Budget**:
   - CPU/RAM only (`OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1`), zero GPU/Slurm.
   - Lean peak RSS: Mathlib-free `Int` shards `< 2 GiB`; Mathlib-importing modules `< 7.8 GiB` (measured via `/usr/bin/time -v`).
   - Python/C++ peak RSS `< 8 GiB` per worker.
4. **JSON, Path & Verdict Hygiene**:
   - Every JSON output MUST be strict RFC 8259 (no `NaN`/`Infinity`, no duplicate keys, no personal paths).
   - Every track's `summary.json` is the authoritative machine-readable verdict (`PASS` / `VERIFIED` / `M1_CERTIFIED_BELOW_PS` / `M1_REFUTED` / `UNDECIDED` / `CANDIDATE_REQUIRES_VERIFICATION` / `GATE_FAILED` / `FALLBACK_RETAINED`); exit code `0` on fail-closed `GATE_FAILED` is NEVER misreported as success.
5. **Strict Authorship Separation**:
   - Codex (`WP-5A`, `WP-5B`) outputs ONLY source code, Lean files, build/audit logs, and machine-readable `summary.json` (plus minimal machine-structured `.toml`/`.txt` index if needed — **NO human-facing prose `.md` narratives**).
   - All human-facing documents (`STAGE5_PLAN.md`, `REPORT.md`, `ANALYSIS.md`, `paper/main.tex`, `paper/make_figures.py`) are strictly authored by **Gemini or Claude** (never Codex/GPT).
6. **Git Discipline**:
   - Local atomic commit on `t3/w4-perdew-sun-bound` only; **NEVER `git push`**.

---

## 3. Parallel Write-Disjoint Work-Package Decomposition

### Phase 1 (4 Concurrent Write-Disjoint Work Packages)

#### `WP-5A` — M1 Dual+Primal Squeeze & New C++17 Directed-Rounding Continuum Record
- **Exclusive Write Allowlist**: `attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5a_m1_squeeze/`
- **Primary Model**: Codex `gpt-6.3-astra xhigh`
- **Technical Specification**:
  1. **Dual Search with Mandatory Contact-Tail Feasibility**:
     - Expand `E4`/`E6` Hermitian Laguerre + multi-rate Yukawa dictionary with `Clarabel` active-subspace SDP + `HiGHS` pricing + dense knot refinement (`≥ 1,200` dyadic knots).
     - **Mandatory Fix for R1 P1-1**: explicitly enforce the slowest unscaled Yukawa contact sign constraint across **all Mellin phases** during BOTH continuous search and rational quantization (eliminating the `θ²` vs `θ³` positive residual observed at `θ = 10⁻³⁰, u = 1024`).
     - Validate zero positive deficit on ≥ 2 independent offset holdout grids AND check `192-bit Arb` point audit at extreme corners (`θ ∈ {10⁻³⁰, 10⁻¹⁸, 10⁻¹⁰}`, `u ∈ {128, 1024, 4096}`).
  2. **Standalone C++17 Directed-Rounding Continuum Verifier** (`verify_m1_laguerre.cpp`, `-std=c++17 -O3 -frounding-math -fno-fast-math -ffp-contract=off -pthread`, plus `certify_laguerre.py` using `flint`/Arb & `fractions.Fraction`):
     - Directly reuse the proven structure of `stage4_track_4b1_m1_infimum/verify_extended.cpp:395–476, 684–716` for direct tail, scaled tail, and small-scale partition proofs, preserving per-thread `FE_UPWARD` / FTZ-DAZ / `fetestexcept` checks.
     - Expand order/array limits beyond `verify_extended.cpp:154–159, 185, 299, 459` (`m ≤ 4`, degree 8) to support E6 (`m ≤ 6`, product polynomial degree up to `12`) under the exact `d! L_d^{1/2}` normalization (`M1MellinAPI.lean:91`), bounding oscillatory polynomial factors `|d! L_d^{1/2}(p r²)| exp(-p r²)` termwise on `[u₀, ∞)` via an explicit analytic crossover radius past which monotone decay holds (never assuming monotone decay before the crossover!).
     - Mandatory negative self-tests: confirm the verifier **REJECTS specifically due to positive residual / tail sign failure (NOT parse failure!)** on (a) an intentional interior active-box violation, (b) the `Probe 5A-0` failing candidate reconstructed from `stage5_probe_5a0_m1_clarabel/{polished_lift.npz, polished_refined.npz}` + original Gram data (`refine_probe.py:4–7, 39–40`, which has `+3.564e-79` at `θ=10⁻³⁰, u=1024`), and (c) an intentional large-$u$ oscillatory tail violation!
  3. **Exact Decision & Stop Rules (R1 P1-2, R2 P1-1)**:
     - Compare certified exact rational upper bound $C_{\mathrm{exact}}$ against $C_{\mathrm{PS}}$ strictly via **exact two-sided rational $\pi$ bounds** (`assemble.py:89–94`) OR **rigorous `Arb` ball arithmetic** on `32*pi*1000^3*C^3 - 81*1174^3` (NEVER plain unrigorous Decimal; if the rigorous enclosure straddles `0`, increase precision or emit `UNDECIDED`), and against Stage 4's exact rational fraction $C_{\mathrm{Stage4}}$ via exact `Fraction` comparison!
     - **Primal side**: adaptive log-$k$ phases/cutoffs + compact Rayleigh cuts + continuum marginal/operator bounds covering **all radii, the contact block, and both low/high spectral tails**.
     - **Verdict**:
       - `M1_CERTIFIED_BELOW_PS` iff continuous directed-rounding + exact rational upper strictly satisfies `cube_test(C_exact) < 0`;
       - `M1_REFUTED` (**M1-method-only**, not counterexample to Perdew–Sun!) iff a full-spectrum certified primal lower bound strictly satisfies `cube_test(E_lower) > 0`;
       - `UNDECIDED` otherwise (if time limit reached without beating $C_{\mathrm{Stage4}}$ or $E_{\mathrm{Stage4}}$, retain Stage 4 exact rational bracket honestly!).
  4. **Deliverables** (strict RFC 8259, zero personal paths): `verify_m1_laguerre.cpp`, `certify_laguerre.py`, `replay.sh` (`replay.sh verify`), `summary.json`, `record_cert.json` (self-contained), `primal_audit.json`.

#### `WP-5B` — Beyond-M1 Concentric-Shell Arb Certification + Pure Lean 4.34.1 3D Formalization
- **Exclusive Write Allowlist**:
  - `attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5b_beyond_m1/`
  - **3 new additive Lean modules**:
    - `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/CoreTangent.lean`
    - `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/TwoDropletUpper.lean`
    - `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/LocalizedAngularDual.lean`
  - Compiled `.olean` written explicitly via `-o .lake/build/lib/lean/PerdewSunSchurPSD/<Mod>.olean` (**DO NOT touch `verify_all.sh` or `FullAxiomAudit.log`**; save module axiom audit logs inside `stage5_track_5b_beyond_m1/logs/`).
- **Primary Model**: Codex `gpt-6.3-astra xhigh`
- **Technical Specification**:
  1. **Exact Lean 4.34.1 Operator Class & Interface Alignment (R1 P1-4, P1-5, P1-6)**:
     - Reuse committed `SchurPSDDuality.lean` (`FiniteRankRDM`, `AdmissibleTest`, `DualIntegrable`, `exchangeHole_le_density_mul`, `integral_exchangeHole_le_density`, `schur_psd_integral_nonneg`) and `TwoDropletMoments.lean` (`TwoDroplet.coreDensity`, `TwoDroplet.haloDensity`, `TwoDroplet.cloudDensity`, `TwoDroplet.Icloud`, `TwoDroplet.Dcore`) **strictly read-only**.
     - State all primary theorems cleanly for `FiniteRankRDM` with explicit measurability, boundedness, finite Hartree energy, `AdmissibleTest` / `DualIntegrable` hypotheses; if extending to countable finite-trace contractions on a fixed cloud, prove the **fixed-density countable-trace extension explicitly** (do NOT apply the uniform-constant Fatou lemma to truncated spectral projections whose density differs from `cloudDensity`!).
     - **`CoreTangent.lean`**: prove $\frac{1}{r+s} - u(r) - u(s) = \frac{(r+s-R)^2}{R^2(r+s)} \ge 0$ for $r,s,R > 0$ and $u(r) = (R-r)/R^2$; lift off the measure-zero diagonal via $|x-y| \le |x|+|y|$ (`2 * coulombHalf ≥ 1/(|x|+|y|)`) using only the positive part $u_+$ against the pointwise bound `exchangeHole_le_density_mul` (`SchurPSDDuality.lean:56`) and row-integral bound `integral_exchangeHole_le_density` (`SchurPSDDuality.lean:105`), yielding the 3D continuum variable-$\mu$ single-region upper bound.
     - **`TwoDropletUpper.lean`**: under explicit `density γ =ᵐ cloudDensity` (exact Stage 4 `TwoDropletObstruction` cloud: core mass `151/150` radius `1`, halo mass `149/150` radius `10000`, separation `10002`), prove:
       - translated halo self-energy & Newton cross-term bounds,
       - exact core moments $\mathbb{E}[u] = 4/5$, $\mathbb{E}[u_-] = 13/163840$ at $R = 3/4$,
       - **exact rational LOWER bound on `TwoDroplet.Icloud^3`** (complementing Stage 4's upper bound!),
       - final strict inequality: $-E_x[\gamma] < \frac{1092011}{1000000}\,I_{\mathrm{cloud}} < C_{\mathrm{PS}}\,I_{\mathrm{cloud}}$ (exact rational cubic proof `1092011/1000000 < C_PS`, zero $Q/G$ needed!).
     - **`LocalizedAngularDual.lean`**:
       - First prove the **general 3D continuum finite-real-feature localized Schur-PSD pairing theorem** for any finite family of measurable real feature functions $f_m(x)$ (`∑_m f_m(x) f_m(y)` is PSD on `FiniteRankRDM` with explicit `DualIntegrable` hypotheses, defining origin direction cleanly on $\mathbb{R}^3 \setminus \{0\}$ with $\{0\}$ measure zero!).
       - Second, connect Legendre kernels $P_\ell(\hat x \cdot \hat y)$ using actual Mathlib 4.34.1 APIs (**`Polynomial.shiftedLegendre`** and **`inner ℝ`** — NEVER nonexistent `Polynomial.legendre` or `Real.inner`!): prove the exact harmonic-polynomial Gram identity $P_\ell(\hat x \cdot \hat y) = \sum_{m=1}^{2\ell+1} p_{\ell,m}(\hat x) p_{\ell,m}(\hat y)$ either in general or explicitly verified for a stated finite angular cutoff $\ell \in \{0, \dots, L_{\mathrm{lean}}\}$ (e.g., $L_{\mathrm{lean}} \ge 14$ covering all three `lane` shells, or general $\ell$ via Funk–Hecke/homogeneous harmonic basis!) — **ZERO uninstantiated axioms or unproved addition-formula hypotheses**!
  2. **Rigorous `python-flint`/Arb Concentric-Shell Continuum Certification (R1 P1-7, R2 P1-3)**:
     - Certify all 5 concentric-shell profiles (`lane N=2,3,4` and `p0 N=8,64`) strictly below $C_{\mathrm{PS}}$ using **rigorous `Arb` ball arithmetic**:
       - Enclose the Lane–Emden ($n=3$) ODE solution, first zero $S_1$, total mass, normalization, and denominator $I[\rho]$ **lower bound** rigorously in `Arb` (no unverified float ODE/rootfinding!).
       - Explicitly certify **price non-negativity $\mu(r) \ge 0$ everywhere** (e.g., non-negative Bernstein weights $z_i \ge 0$ on $[0, a_{\max}]$) AND rigorously enclose the **price integral $\int \mu(x)\rho(x)\,dx$** in `Arb` (certifying the **complete dual objective** $\bigl(\int \mu\rho + \text{positive-part integral}\bigr) / I[\rho]_{\mathrm{lo}} < C_{\mathrm{PS}}$!).
       - Verify exact rational Gram PSD for each angular channel $\ell$ via exact rational $\mathrm{LDL}^\top$.
       - Certify the 3-variable radial-angular positive-part integral using the singularity-removing substitution $r = s t$, $d = s - r + 2 r x$, $\cos\vartheta = 1 - 2x + 2tx(1-x)$ with rigorous `Arb` enclosures on cross-zero subboxes (finite screening kernel has zero infinite-$\ell$ truncation tail because the full Coulomb kernel $1/|x-y|$ is retained verbatim!).
       - Re-verify **14/14 physical regressions PASS** (zero violation).
  3. **Deliverables** (strict RFC 8259, zero personal paths): 3 compiled + axiom-audited `.lean` modules, `verify_arb.py`, `selftest.py`, `summary.json`, `logs/axiom_audit.log`.

#### `WP-5C` — Pure Lean 4.34.1 All-Density `< 1.100` Record (Mathlib-Free `Int` Shards + Real Soundness Bridge)
- **Exclusive Write Allowlist**:
  - `attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100/`
  - **Only upon passing Milestone 5C-1 Gate**: additive Lean modules `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/M1Int*.lean` (compiled via per-file `-o .lake/build/lib/lean/PerdewSunSchurPSD/<Mod>.olean`; **DO NOT touch `verify_all.sh` or `FullAxiomAudit.log`**; if Milestone 5C-1 triggers `FALLBACK_RETAINED`, keep ALL prototype `.lean` files strictly inside `stage5_track_5c_lean_1100/` with ZERO files left in `lean/PerdewSunSchurPSD/`!).
- **Primary Model**: Claude Opus 5.5 `xhigh`
- **Technical Specification (Incorporating R1 P0-1, P1-3, P2-1, P2-2, P2-3, P2-6)**:
  1. **Exact Target Theorem (R1 P0-1)**:
     - Reuse **`M1ContactBridge.lean:1628–1633`** (`PerdewSunSchurPSD.m1_mellin_contact_bound_ennreal`, plus countable finite-trace version at `:1797`) for the Stage 4 validated rank-7 `MellinCertSpec` witness (`C = 1.099840561231 < 1.100`, `c0 ≈ 0.363640820183` from `stage4_track_4a1_lean_hermite/candidate.py`) — or a leaner re-optimized `MellinCertSpec` verified `< 1.100` in `flint`/Arb.
     - Explicitly discharge ALL hypotheses of `m1_mellin_contact_bound_ennreal`: `MellinReducedOK`, `α > 0`, `g ≥ 0`, moment integrability, and exact rational objective bound **including `c0`** strictly `< 11/10 = 1.100` (target `≤ 10999/10000`).
  2. **Milestone 5C-1 (Hard End-to-End Real-Soundness & Resource Gate)**:
     - Build the **Mathlib-free** pure-`Init` fixed-point `Int` arithmetic & tensor-Bernstein checker (`M1IntCore.lean`, `M1IntExp.lean`, `M1IntBernstein.lean` — zero Mathlib import, `< 2 GiB` RSS).
     - Build the **complete Real soundness bridge** (`M1IntSoundness.lean`) proving from the certificate parameters (ZERO offline-correctness assumptions! — R1 P1-3 & P2-2):
       - fixed-point `Int` floor/ceil rounding soundness;
       - rational enclosures of $\sqrt{\cdot}$, $\pi$, and the irrational half-integer power factor `(p q θ² / (p + q θ²) / π)^{3/2}` (reusing `M1MellinCertDataGaussianReal` / `stage4_track_4a1_lean_hermite/taylor.lean.in` proven techniques — NOT falsely claiming $s=\theta^{1/3}$ eliminates it!);
       - signed `Real.exp` Taylor remainder + fixed-point `Int` anchor squaring;
       - two-hat piecewise-linear $h(u)$ & $\theta^6 h(\theta u)$ knot-crossing lower bounds;
       - tensor-Bernstein non-negativity soundness & exact dimension matching;
       - small-$\theta$ corner (`witness_reduced` from Stage 4 prototype!) & large-$u$ monotone tail.
     - Generate the **exact offline cover** of `(0,1] × [0, ∞)` in `flint`/Arb, identify the **heaviest** shard (most panels/checks), compile it via `./scripts/build_queue.sh lake env lean -DwarningAsError=true -o ...` (`decide +kernel`, zero axioms, `< 2 GiB` RSS) AND prove the **actual `Real` inequality on that shard's box** through `M1IntSoundness.lean` (measuring real compile time & RSS of BOTH the heaviest shard AND `M1IntSoundness.lean` via `/usr/bin/time -v`!).
     - **Hard End-to-End GO Gate (R1 P2-3, R2 P1-4)**:
       Let `P_slots` be the actual available queue concurrency (default `P_slots = 1` conservative unless multi-slot concurrency is verified free under `build_queue.sh`). Compute:
       `projected_total_wall = ceil(N_shards / P_slots) * measured_heaviest_shard_wall + measured_core_and_soundness_wall + estimated_final_glue_wall`
       (note `measured_heaviest_shard_wall` already includes per-shard import & queue overhead).
       - **GO to Milestone 5C-2** iff `projected_total_wall ≤ 45 min`, shard peak RSS `< 2 GiB`, and Mathlib glue peak RSS `< 7.8 GiB`!
       - **HONEST FALLBACK** otherwise: keep all prototypes inside `stage5_track_5c_lean_1100/`, record `status = "FALLBACK_RETAINED"` with exact measured `STAGE5_LEAN_COST_CURVE.json` and preserve `1.141033081649` intact with zero unregistered files in `lean/PerdewSunSchurPSD/`.
  3. **Milestone 5C-2 (Full Shards & Final Theorem, if GO)**:
     - Compile all shards `M1IntShard01..K.lean` + `M1IntCertified.lean` exporting `m1_lean_lt_1100_all_density_ennreal` and `m1_lean_lt_1100_countable_trace` (`C ≤ 10999/10000 < 11/10`), zero `native_decide`, zero warnings, `./scripts/verify_axioms.sh` PASS across every new module (logs saved in `stage5_track_5c_lean_1100/logs/`).

#### `WP-5D-1` — Full Calibrated `PySCF 2.15.1` Real-3D Quantum-Chemistry Scan
- **Exclusive Write Allowlist**: `attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5d_pyscf_scan/`
- **Primary Model**: Claude Opus 5.5 `high`
- **Technical Specification (Incorporating R1 P1-8, P1-9)**:
  1. **Validated Basis Matrix & Memory-Safe Contractions (R1 P1-8)**:
     - Screen **≥ 200 distinct verified real 3D single-spin states** across 5 axes:
       - Axis 1 (Basis convergence): `H, He, H2` through `cc-pVDZ`, `aug-cc-pVTZ`, `aug-cc-pVQZ`, `aug-cc-pV5Z`; **`Li` explicitly through `cc-pVDZ`, `aug-cc-pVTZ`, `aug-cc-pVQZ`, `cc-pV5Z`** (recording `Li/aug-cc-pV5Z` as `absent_in_pyscf_2_15_1`, never crashing!).
       - Axis 2 (Atoms/ions/spins): 1st–3rd row atoms & key ions, both $\alpha$ and $\beta$ spin channels.
       - Axis 3 (Stretched dissociation curves): `H2, H2+, N2, F2, LiH, C2, Be2`.
       - Axis 4 (Fractional-occupation natural orbitals): CASSCF/MP2/FCI single-spin natural orbitals ($0 \le n_i \le 1$).
       - Axis 5 (Complex broken-TRS): systematic $p_\pm, d_\pm$ and complex-MO / finite-field states on `C, N, O, Ne, H3, H4`.
     - For large AO counts (`nao > 36`, e.g., `H2/aug-cc-pV5Z` with 160 AO), use **chunked/MO-transformed ERI contraction** (keeping peak RSS `< 2 GiB`, NEVER allocating a 4.88 GiB dense 4-index array!).
  2. **Genuinely Independent Dual-Route Verification & Fail-Closed Gate (R1 P1-9, R2 P1-5, P1-6)**:
     - **Route 1 vs Route 2 for $X$ (on 100% of verified states — NO `nao > 36` skip!)**:
       - Route 1: `PySCF` module function `pyscf.scf.hf.get_jk(mol, P_R, hermi=1, with_j=False)[1]` for real part + independent antisymmetric **`pyscf.scf.hf.get_jk(mol, P_I, hermi=0, with_j=False)[1]`** (verifying exact sign convention $-\frac{1}{2}\operatorname{Tr}(P_I K[P_I]) = +\frac{1}{2}\sum P_{I,\mu\nu}P_{I,\lambda\kappa}(\mu\lambda|\nu\kappa)$ against exact 4-index contraction in `selftest.py`!).
       - Route 2: independent **MO-basis / chunked `int2e` contraction** $\frac{1}{2}\sum_{ij} n_i n_j (ij|ji)$ using occupied complex natural orbitals $C_\sigma$ (genuinely different algorithm from AO `get_jk`, works seamlessly for complex $P_\sigma$ AND scales cleanly to 160 AO with low RAM!).
       - Tolerance: `X_rel_diff ≤ 1e-6`.
     - **Dual DFT grids for $I$**: `treutler-L5` vs `mura_knowles-L7` (`I_spread ≤ 1e-5`).
     - **Physical validity & complex ring verification**:
       - Exact spin trace `|tr(P_σ S) - N_σ| ≤ 1e-6`, generalized eigenvalues `0 ≤ λ_i ≤ 1` (`tol 1e-8`), Hermiticity (`1e-10`), SCF convergence check.
       - Adopt Stage 4's **non-negative normalized real-space ring invariant** $\mathcal{R}(x,y,z) = |\operatorname{Im}(\gamma_{xy}\gamma_{yz}\gamma_{zx})| / |\gamma_{xy}\gamma_{yz}\gamma_{zx}| \ge 0$ (never signed, so negative imaginary parts like `H3`'s `-2.96e-6` are never missed!). **100% of genuinely complex states** ($\mathcal{R} > 10^{-6}$) have their saved 3-point spatial witness re-evaluated directly in **60-digit Decimal** (`ring_hp_rel_dev ≤ 1e-9`).
       - Exact 60-digit Decimal `cube_test` on ratios (explicitly documenting binary64 quadrature input precision, matching Stage 3/4 discipline).
     - **Strict Verdict & Accounting**:
       - Follow Stage 4 `WP-4B-3` (`verify_gate.py:641–655` & `make_summary.py`): strict precedence `GATE_FAILED > CANDIDATE_REQUIRES_VERIFICATION > UNDECIDED`, preserve ALL raw & rebuilt exceedances verbatim (including overflowing ints / malformed siblings), fail-closed strict RFC 8259 JSON, zero personal paths, count only verified distinct physical states toward the `≥ 200` target.
  3. **Deliverables**: `ps_core.py`, `ps_scan.py`, `verify_gate.py`, `make_summary.py`, `selftest.py`, `scan_results.json`, `verify_gate.json`, `summary.json`, `ANALYSIS.md`.

---

### Phase 2 (Sequential Integration, Paper Upgrade, Cross-Model Blind Code Review & Commit)

1. **Lean Audit Integration (`WP-5-INT`, single sole writer to `verify_all.sh` & `FullAxiomAudit.log`)**:
   - After `WP-5B` and `WP-5C` complete and pass independent code review, register all finalized Stage 5 Lean modules in `lean/verify_all.sh` (`modules`, `expected`, namespace `case`-map), run full `verify_all.sh` across all `31 + N` modules (atomic log replacement on exit 0), and verify `100%` transitive axiom audit PASS.
2. **Human-Facing Notes, Paper & Report Upgrade (`WP-5D-2`, strictly independent Gemini or Claude subagent)**:
   - Author human-facing summaries for `WP-5A`/`WP-5B` (if needed, strictly from their verified `summary.json` verdicts — never trusting exit code 0 alone!).
   - Upgrade `attempts/Conjectures/W4_PerdewSunNewTools/paper/main.tex` & `paper/make_figures.py` with ALL verified Stage 1–5 results, compile with `tectonic` (**0 errors, 0 Overfull `\hbox`, 0 `??`**, inspect rendered figures/PDF).
   - Update `attempts/Conjectures/W4_PerdewSunNewTools/REPORT.md` with Stage 5 section, exact verified verdicts from `summary.json`, and GPT R3's P2 fix (`mkdir -p .lake/build/lib/lean/PerdewSunSchurPSD` at line 230).
3. **Independent Cross-Model Blind Code Review (Zero-Parent-History)**:
   - Non-author, different-family reviewers audit every track:
     - Claude Opus 5.5 reviews Codex's `WP-5A` & `WP-5B` (Lean 3D proofs + Arb concentric certifier + C++17 Laguerre verifier);
     - Codex 6.3 xhigh reviews Claude's `WP-5C` (Lean `< 1.100` or fallback) & `WP-5D-1` (PySCF scan/gate/summary/selftest);
     - DeepSeek-V4-Flash max or non-author Claude/Gemini reviews `paper/main.tex`, `REPORT.md`, and integrated `verify_all.sh` + `FullAxiomAudit.log`.
   - Gate: `0 P0 / 0 P1` across all reviews before local atomic commit.
4. **Local Atomic Commit & Main-Orchestrator Report**:
   - Single clean local commit on `t3/w4-perdew-sun-bound` (**NO `git push`**, `git status --short` empty), report SHA to main orchestrator for §21 dual final sign-off.
