# Stage 3 Architecture Plan

## 1. Objective & Hard Acceptance Criteria

Deliver a **100% pure Lean 4.36.0 kernel unconditional formalization** of the 2D untruncated physical $(12,6)$ Lennard-Jones crystallization theorem and strict periodic global uniqueness.

### Top-Level Unconditional Theorem Targets (`Lean/FinalUnconditionalTheorem.lean`)

Using **only** pure mathematical definitions from `LJBochnerKernel` and `LJ2DAnalyticBridgeAndUniqueness` (zero numerical hypotheses, zero `AtomicBarriers` / `hinv` / `hPoisson` / `hd` / `ha` assumptions):

```lean
theorem lj2d_unconditional_exact_crystallization :
    (∀ N ≥ 1, ∀ X : Fin N → Point2, CollisionFree X →
      e_tri Z_A2_6 Z_A2_12 ≤ ljEnergy X / N) ∧
    Tendsto E_min atTop (𝓝 (e_tri Z_A2_6 Z_A2_12))

theorem lj2d_unconditional_periodic_global_uniqueness
    {M : ℕ} (hM : 0 < M) (C : PeriodicConfiguration M)
    (henergy : C.energy = e_tri Z_A2_6 Z_A2_12) :
    ∃ T : Point2 → Point2, Isometry T ∧
      C.sites = T '' a2Set (a_star Z_A2_6 Z_A2_12)
```

### Hard Verification & Resource Red Lines
- **Axioms**: Every public `.thmInfo` in every module (enumerated directly from the Lean `Environment`, not regex/awk) MUST depend ONLY on `[propext, Classical.choice, Quot.sound]`.
- **Compiler flags**: `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, `dep_skews = 0` (full rebuild from source in clean `.olean` directory).

---

## 2. Frozen Mathematical Interfaces

### 2.1 Frozen Banach Spaces & 21D Schur System
- **Finite space**: `FiniteSpace := PiLp 1 (fun _ : Fin 21 => ℝ)` (using Mathlib's `PiLp.norm_eq_of_L1`), where:
  - Index `0` is the **fixed origin coordinate** (`a₁ 0 = C₀`, `a₂ 0 = C₀`, `C₀ = 12471189/10^6`).
  - Indices `1..20` are the 20 finite Hermite unknowns at the 10 finite nodes `FIN = (1, 3, 4, 7, 9, 12, 13, 16, 19, 21)` (value & derivative pairs).
- **Tail space**: `TailCoord := TailNode × Fin 2` (single real Hermite coordinate per index, NEVER `ℝ × ℝ` which defaults to max norm), `TailSpace := lp (fun _ : TailCoord => ℝ) 1`.
- **21D Block Operators**:
  - `R : FiniteSpace →L[ℝ] FiniteSpace` has row `0` and column `0` identically `0`; the origin column's action on rows `1..20` stays inside `r₁, r₂`, while `r₁ 0 = C₀` and `r₂ 0 = C₀`.
  - Thus `1 - R` and `1 + R` are block-diagonal `diag(1, I₂₀ ∓ R₂₀)` in `ℓ¹`, with exact inverse norms `max(1, N_±) = N_±` (`N_+ ≤ 1616/100`, `N_- ≤ 389/100`), matching the certificate bounds!
  - `B : TailSpace →L[ℝ] FiniteSpace` outputs `0` on coordinate `0`, forcing `z.u1 0 = a₁ 0 = C₀` and `z.u2 0 = a₂ 0 = C₀` identically.
  - `C, A : FiniteSpace →L[ℝ] TailSpace` include column `0` (the origin column acting on tail nodes!), so `‖a₁‖₁ + ‖a₂‖₁ ≤ 92` ALREADY includes `2*C₀` and the tail target `s₁, s₂` excludes the origin column!
  - **Simplification**: Bound `‖s₁ + s₂‖₁` and `‖s₁ - s₂‖₁` using the positive integral majorant from period 1 onward (`≤ 1.22502 × 10⁻²⁸ ≤ 10⁻²⁵`), eliminating first-period sign-cancellation proofs.
  - Thus `LJMod36AtomicCert.lj_mod36_schur_error_bounds` applies **verbatim**!

### 2.2 Scaled Exponential Integral `F_n(x) = e^x E_n(x)` & Kernel IV Engine
- **Never compute unscaled `E_n(x)` then multiply by `exp(x)`**. Work exclusively with:
  $$F_n(x) := e^x E_n(x) = \int_0^\infty \frac{e^{-x u}}{(1+u)^n}\,du \quad (n \in \{1,\dots,6\}, \; x > 0; \text{ and } F_n(0) = \tfrac{1}{n-1} \text{ for } n \ge 2).$$
- **Asymptotic regime (`x ≥ 100`)**: $K$-fold IBP yields exact alternating partial-sum bracketing with remainder bounded by $(n)_K / x^{K+1}$. At `x ≥ 100`, `K = 94`, the $n=6$ truncation error is $\le 7.78 \times 10^{-37}$.
- **Scaled doubling identity (`0 < x < 100`)**:
  $$F_n(y) = \int_0^1 \frac{e^{-y u}}{(1+u)^n}\,du + 2^{1-n} e^{-y} F_n(2y),$$
  applied for the exact number of doubling steps needed to reach `2^k x ≥ 100` (computed per actual endpoint; zero underflow, zero amplification since $2^{1-n}e^{-y} < 1$).
- **Quadrature on `[0, 1]`**: Composite midpoint Taylor expansion on equal subintervals of `[0, 1]` with explicit $(d+1)$-th derivative bound (calibrated in prototype; e.g., for `y ≤ 100`, 64 subintervals × degree 31 gives truncation error $\le 3.34 \times 10^{-35}$, or fewer subintervals/lower degree for box checks where only $10^{-12}$ is needed).
- **Large nodes**: Compute `exp((π k - c) * s) * F_n(c * s)` directly (never via unscaled `E_n`).
- **Empirical Benchmark (5 mandatory cases)**: Benchmark `decide +kernel` wall-time, peak RSS, and final enclosure width on: (1) `s = 0.04` (`F_n(c*0.04)`), (2) near-node 2nd jet (`s = 3.5`, `m = 4`), (3) largest finite node `s = 21`, (4) tail target `s = 25`, (5) 20×20 inverse right-residual norm `< 1`.

### 2.3 Ewald Splitting for `Z_A2_6`, `Z_A2_12`
- Exact identity proved from `Theta.theta_transform` at $t_* = 2/\sqrt{3}$, $c = \pi t_*$:
  $$\Gamma(s)\pi^{-s} Z_{A_2}(2s) = \frac{t_*^s}{s(s-1)} + \sum_{p \in \mathrm{A2Index}} \int_{t_*}^\infty \left(t^{s-1} + t_*^{2s-1} t^{-s}\right) e^{-\pi Q(p) t}\,dt.$$
- Explicitly enumerate the 90 points in the 11 shells `Q ∈ {1,3,4,7,9,12,13,16,19,21,25}` (via `|m|,|n| ≤ 5` + `decide +kernel`), exclude `Q = 26` via `a2QuadForm_mod_36` (so first omitted shell is `q ≥ 27`), and prove the per-point tail bound $\frac{c^s}{\Gamma(s)} e^{-cq} (\frac{1}{cq - s + 1} + \frac{1}{cq})$ with $r(q) \le 10q$, giving total tail $< 9.1 \times 10^{-41} < 4 \times 10^{-40}$.
- Certify `a_star = (Z_A2_12 / Z_A2_6)^(1/6)` via 6th-power integer check `a_lo^6 * Z6_hi ≤ Z12_lo ∧ Z12_hi ≤ a_hi^6 * Z6_lo` (also proving `98/100 ≤ a_star`).

### 2.4 Scaled $A_2$ Poisson Summation & Differentiation on `Ioo (1/2) 2`
- Explicit unit-covolume bridge: `b := √3 / 2`, `unitA2Vec p := (√b)⁻¹ • a2Vec p.1 p.2`, `shellParameter (unitA2Vec p) = a2QuadForm p.1 p.2`, `ℓ := √b * a_star Z_A2_6 Z_A2_12`, so `ℓ * ‖unitA2Vec p‖ = a_star * ‖a2Vec p.1 p.2‖`.
- Prove absolute integrability of `|wTilde(α)| * ∑_{p} e^{-π α l^2 Q(p)/b}` on `(0, 1]` (`O(α^2) * O(1 + α⁻¹) = O(α)`) before swapping `tsum` and `∫` to establish scaled Poisson summation for `(V_long, W_short)` at all `l > 0`.
- Define `E_lat l := (1/2) * ∑' v : A2Index, f (l • unitA2Vec v.1)` and `R_dual l := l⁻¹ ^ 2 * ∑' v : A2Index, fhat (l⁻¹ • unitA2Vec v.1)`.
- Differentiate term-by-term on the open set `Ioo (1/2) 2` via Mathlib's `hasDerivAt_tsum_of_isPreconnected` using uniform summable majorants `C * Q(v)^{-3}` (accounting for `1/4` scaling and derivative `Q` factors), preserving the outer `l⁻¹ ^ 2` product rule on `R_dual` to prove `hE : HasDerivAt E_lat 0 1`, `he : E_lat 1 = e_tri Z_A2_6 Z_A2_12`, `hz : R_dual 1 = 0`, `hd : HasDerivAt R_dual 0 1`.
- **Simplification**: Bound tail curvature of `V_short` / `W_short` by replacing the signed Laplace density with the sum of absolute positive and negative terms and reusing `LJMod36AtomicCert.lean:78` (`≤ 3.831×10⁻¹⁶ < 10⁻¹⁴` on `[14.5, ∞)` and `≤ 8.243×10⁻²⁶ < 10⁻²⁰` on `[23, ∞)`).

### 2.5 Strict Off-Shell Positivity, Origin Right-MVT & Unconditional Periodic Uniqueness
- **Direct assembly (bypassing `LJMod36AtomicCert.AtomicBarriers`)**: `FinalUnconditionalTheorem.lean` directly combines `poisson_equilibrium_zero_gap`, `bochner_lj_lower_bound_rescaled`, `a2Cluster_energy_tendsto`, and `a2_periodic_global_uniqueness`.
- **Strict positivity helpers** (derived from public `deleted_jet_abs_le`):
  - `deleted_jet_strict_pos`: when `M * v^2 < F(m + v)` for `v ≠ 0`, `0 < J(m + v)`.
  - `unbounded_tail_strict_pos`: on `[14.5, 23)` use barrier `3` (`firstTailRemainder ≈ 0.2348 < 0.116604 * 3 ≈ 0.3498`); on `[23, ∞)` use barrier `54/1000` with `s = 23` anchored to `m = 25` (`s < 23` vs `23 ≤ s`, so `uIcc m s ⊆ [23, ∞)`).
  - On `(0, 1/25]`: prove `0 < JR s` via `JR_lo - tail_curv_err 0 * (1 - s)^2 > 0`.
  - Origin dual transfer `origin_slope_transfer_nonneg_right`: requires ONLY `ContinuousOn` on `Icc 0 (1/25)` + `HasDerivAt` on the open interval `Ioo 0 (1/25)` (no two-sided derivative at `0` where `W_short''` diverges!).
- **Periodic uniqueness bridge (`LJPeriodicUniquenessBridge.lean`)**:
  - Rescaled excess via `Y i := ℓ⁻¹ • X i` and `bochner_double_sum_nonneg Y` (no Fourier rescaling needed).
  - Explicit bijection `Fin M × ℤ × ℤ ≃ C.sites` via `C.distinctCosets`; uniform discreteness for arbitrary non-orthogonal `C.periods` via `C.periods.equivFun.symm` norm lower bound + finite collision exclusion.
  - Box convergence `ljEnergy (box K) / N_K → C.energy` and inset-box counting: any pair `(i₀, j₀)` with offset `(d₁, d₂)` and `slack > 0` contributes `(2K + 1 - |d₁|)₊ (2K + 1 - |d₂|)₊` copies, forcing `liminf ≥ e_tri + slack / (2M) > e_tri`, contradiction!
  - Identity `shellParameter (ℓ⁻¹ • (x - y)) = ‖x - y‖² / (a_star Z_A2_6 Z_A2_12)²` discharges `hd` in `a2_periodic_global_uniqueness`.

### 2.6 Environment-Based Verification & Axiom Audit
- Upgrade `Lean/verify_all.sh` to build all modules in dependency order (including `LJBoxCerts/Shard*.lean`) into a fresh `.olean` dir with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, check all forbidden tokens (including `ofReduceBool`, `megatheorem`), enumerate every public `.thmInfo` directly from the Lean `Environment` for transitive axiom checking (`⊆ {propext, Classical.choice, Quot.sound}`), and independently verify the exact type signatures of the two top-level theorems in `FinalUnconditionalTheorem`.

---

## 3. Module DAG

1. (`Lean/LJKernelIV.lean`, `Lean/LJKernelIVBench.lean`): Pure-kernel `RI`/`CI` arithmetic, Machin `pi`, `sqrt`, `exp`, `sin`, `cos`, scaled `F_n(x) = e^x E_n(x)` (asymptotic `x ≥ 100` + doubling `0 < x < 100`), + 5-case empirical Lean 4.36.0 kernel benchmark!
2. (`Lean/LJA2ThetaPoisson.lean`): `theta_transform`, exact Ewald identity for `Z_A2_6` / `Z_A2_12` with explicit 11-shell enumeration & tail bound `< 9.1×10⁻⁴¹`, unit-covolume scaling, and scaled $A_2$ Poisson summation for Gaussian atoms & `(V_long, W_short)` at all `l > 0`.
3. (`Lean/LJPeriodicUniquenessBridge.lean`): Strict positivity helpers (`deleted_jet_strict_pos`, `unbounded_tail_strict_pos`, `origin_slope_transfer_nonneg_right`), rescaled Bochner excess, `periodic_box_energy_tendsto`, positive-density inset-box counting, and unconditional uniqueness reduction (parameterized cleanly by `JR > 0` off $\mathcal N$ and `98/100 ≤ a_star`).

4. (`Lean/LJEwaldConstants.lean`, `Lean/LJEwaldData.lean`, `Lean/LJEwaldSpectral.lean`, `Lean/LJSineBarrier.lean`): Pure-kernel Ewald certification of `Z_A2_6`, `Z_A2_12`, `a_star`, `98/100 ≤ a_star`, `ell2`, `e_tri`, `C_pos`, `C_neg`, mod-36 constants `Q_a, D_a, P_j, W_{j,c}, W_{j,d}`; plus pure-kernel sine-grid barriers (`3` on `[14.5, 23)`, `54/1000` on `[23, ∞)` with `s=23` anchored at `m=25`, strict off $\mathcal N$).
5. (`Lean/LJMod36Spectral.lean`): `FiniteSpace` (`PiLp 1 (Fin 21)`), `TailSpace` (`lp TailCoord 1`), `finiteSpectral` & `tailSpectral` CLMs on `C(Spectrum, ℂ)`, 2D radial Fourier inversion (`hinv`), integrability (`hint`), realness, radiality, and scaled atomic $A_2$ Poisson summation.
6. (`Lean/LJMod36Operators.lean`, `Lean/LJMod36PoissonDeriv.lean`): `lem:psi-monotone`, 21D block operators `R, B, C, A, D`, concrete instantiation of `lj_mod36_schur_error_bounds`, exact Hermite node interpolation on $\mathcal N$, curvature bounds (with positive majorant), and term-by-term differentiation of `(E_lat, R_dual)` on `Ioo (1/2) 2` at `l = 1`.

7. (`scripts/24_generate_lean_kernel_certs.py`, `Lean/LJOperatorNumericCert.lean`, `Lean/LJBoxCerts/CollapsedData.lean`): Generator emits pure integer witness tables (NOT trusted); `LJOperatorNumericCert.lean` proves all operator norms, 20×20/21×21 inverse norms via `InverseEnclosure`, `‖a₁‖₁ + ‖a₂‖₁ ≤ 92`, `‖Y_T‖₁ ≤ 10⁻²⁵` (via positive majorant), coordinate enclosures of `a₁, a₂`, and curvature envelopes inside Lean kernel.
8. (`Lean/LJBoxCerts/Common.lean`, `Shard0.lean` .. `Shard6.lean`): `Common.lean` proves generic box soundness; each shard owns its own disjoint proof file (`Shard0` = 40 origin boxes on `(0, 0.04]`; `Shard1..6` = 257 half-cell boxes on `[0.04, 14.5]`).

9. **Integration**: `Lean/FinalUnconditionalTheorem.lean` + upgraded `Lean/verify_all.sh` full rebuild & environment axiom audit.
