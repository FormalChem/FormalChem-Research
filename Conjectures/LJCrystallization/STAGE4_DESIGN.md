# Stage 4 Architecture Plan (v3): Unconditional Finite-$N$ Statistical & Local Crystallization to $a^* \Lambda_{\mathrm{tri}}$ (100% Pure Lean 4.36.0 Kernel)

> - Exact Lean identifiers `LJMod36PoissonDeriv.ℓ` and `LJMod36PoissonDeriv.aStar` (replacing nonexistent `LJEwaldConstants.ell` / `LJEwaldConstants.a_star`); explicit finite candidate shell set & `Node.val : ℤ → ℕ` positivity cast in the compactness limit; exact reference `LJ2DAnalyticBridgeAndUniqueness.e_tri_lt_neg_thirteen_fourths`.
> - Markov split on `C` partitions strictly into `D := G ∩ BadGeom N` (each `≥ gap / 2`) vs `C \ D` (each `≥ -τ * gap / 8`), combined with `|BadGeom N| ≤ |Gᶜ| + |D|`.
> - `δ`-independent universal constants `K_pack(R) := Nat.ceil ((4 * R / aStar + 1) ^ 2)` and `L_V := 12 * (100 / 97 : ℝ) ^ 13 + 12 * (100 / 97 : ℝ) ^ 7` remove circularity in choosing `η` before `δ_snap`; explicit field-by-field `CleanEnergyData` signature frozen in §4.
> - Mathlib `LinearIsometryEquiv.trans` order corrected to `reflX.trans (rot2D α)` (`(reflX.trans (rot2D α)) x = rot2D α (reflX x)`), matching `rot2D (θ + α) (reflX y)`.

---

## 1. Objective & Scope

Following Stage 3 (`Lean/FinalUnconditionalTheorem.lean`), prove unconditionally inside the **pure Lean 4.36.0 kernel** (`[propext, Classical.choice, Quot.sound]` only; `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`):

For **ANY** sequence of finite collision-free planar configurations `X : ∀ N : ℕ, Fin N → Point2` (`∀ N, Function.Injective (X N)`) with asymptotically optimal energy per particle
$$\lim_{N \to \infty} \frac{\mathrm{ljEnergy}(X_N)}{N} = e_{\mathrm{tri}}(Z_{A_2}(6), Z_{A_2}(12))$$
(in particular, every sequence of finite-$N$ global ground states):

1. **Theorem 4.1 — Quantitative Off-Shell Pair Concentration & Hard-Core Exclusion** (`lj2d_unconditional_pair_excess_concentration`):
   - For every `R₀ > 0` and `δ > 0`, there exists `c > 0` such that for every `N ≥ 1` and every collision-free `X : Fin N → Point2`, the number of ordered pairs `(i, j) : Fin N × Fin N` with `i ≠ j`, `‖X i - X j‖ ≤ R₀`, and `∀ n : LJMod36Spectral.Node, |‖X i - X j‖ - a_star * Real.sqrt (n.val : ℝ)| ≥ δ` is at most
     $$\frac{2 N}{c} \left(\frac{\mathrm{ljEnergy}(X)}{N} - e_{\mathrm{tri}}(Z_{A_2}(6), Z_{A_2}(12))\right).$$
   - In particular, whenever `ljEnergy (X N) / N → e_tri`, the count of such bad ordered pairs divided by `N` tends to `0`.

2. **Theorem 4.2 — Complete Local Configuration Convergence to $a^* \Lambda_{\mathrm{tri}}$**:
   - **(a) Exact non-shell ball bijection & Hausdorff convergence** (`lj2d_unconditional_local_crystallization_nonshell`): For every `R > 0` not lying on an exact $A_2$ lattice shell (`∀ p : ℤ × ℤ, ‖a_star • a2Vec p.1 p.2‖ ≠ R`) and every `ε > 0`, as `N → ∞`, the fraction of particles `i : Fin N` for which there exists a linear isometry equivalence `Q : Point2 ≃ₗᵢ[ℝ] Point2` and a bijection between `{j : Fin N | ‖X N j - X N i‖ ≤ R}` and `{p : ℤ × ℤ | ‖a_star • a2Vec p.1 p.2‖ ≤ R}` sending `i ↦ (0, 0)` and satisfying `‖(X N j - X N i) - Q (a_star • a2Vec p.1 p.2)‖ < ε` for every matched pair (hence exact Hausdorff distance `< ε` on `closedBall 0 R`, zero vacancies, zero interstitials) tends to `1`.
   - **(b) Arbitrary-`R` collar-matched bijection** (`lj2d_unconditional_local_crystallization_collar`): For **every** `R > 0` (including exact shell radii `R = a* √q`) and every `ε ∈ (0, a_star / 4)`, as `N → ∞`, the fraction of particles `i : Fin N` for which there exist `Q : Point2 ≃ₗᵢ[ℝ] Point2`, a subset `S : Finset (Fin N)` satisfying
     $$\{j : \mathrm{Fin}\; N \mid \|X_N j - X_N i\| \le R - \varepsilon\} \subseteq S \subseteq \{j : \mathrm{Fin}\; N \mid \|X_N j - X_N i\| \le R + \varepsilon\},$$
     and a bijection `φ : {p : ℤ × ℤ | ‖a_star • a2Vec p.1 p.2‖ ≤ R} ≃ S` with `φ (0, 0) = i` and `∀ p, ‖(X_N (φ p) - X_N i) - Q (a_star • a2Vec p.1 p.2)‖ < ε` tends to `1`.

3. **Theorem 4.3 — Empirical Palm / Local Observable Weak Convergence**:
   - Let `m : ℕ`, let `φ : Fin m → Point2 → ℝ` be continuous with compact support (`∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)`), and let `F : (Fin m → ℝ) → ℝ` be continuous and bounded (`∃ M, ∀ u, |F u| ≤ M`).
   - Note: both finite sums `∑ j : Fin N, φ k (X N j - X N i)` and lattice sums `∑' p : ℤ × ℤ, φ k (Q (a_star • a2Vec p.1 p.2))` **include the origin** (`j = i` and `p = (0, 0)`), and compact support ensures the lattice `tsum` is a finite sum over `a2Finset R` for any `R` containing `⋃_k supp(φ k)`.
   - **(a) `O(2)`-invariant local observables** (`lj2d_unconditional_palm_o2_invariant`): If `F` is `O(2)`-invariant on the triangular lattice (`∀ Q : Point2 ≃ₗᵢ[ℝ] Point2, F (fun k => ∑' p : ℤ × ℤ, φ k (Q (a_star • a2Vec p.1 p.2))) = F (fun k => ∑' p : ℤ × ℤ, φ k (a_star • a2Vec p.1 p.2))`), then
     $$\lim_{N \to \infty} \frac{1}{N} \sum_{i : \mathrm{Fin}\; N} F\!\left(k \mapsto \sum_{j : \mathrm{Fin}\; N} \varphi_k(X_N j - X_N i)\right) = F\!\left(k \mapsto \sum'_{p \in \mathbb{Z}^2} \varphi_k(a^* \cdot \mathrm{a2Vec}\; p.1\; p.2)\right).$$
   - **(b) General observables under `SO(2)` rotational averaging** (`lj2d_unconditional_palm_so2_averaged`): For EVERY bounded continuous `F : (Fin m → ℝ) → ℝ` (no symmetry assumption on `F`), with `rot2D θ : Point2 ≃ₗᵢ[ℝ] Point2` the planar rotation by angle `θ`, the `SO(2)`-averaged empirical Palm expectation converges to the triangular-lattice rotational average:
     $$\lim_{N \to \infty} \frac{1}{N} \sum_{i : \mathrm{Fin}\; N} \frac{1}{2\pi} \int_0^{2\pi} F\!\left(k \mapsto \sum_{j : \mathrm{Fin}\; N} \varphi_k(\mathrm{rot2D}\;\theta\;(X_N j - X_N i))\right) d\theta = \frac{1}{2\pi} \int_0^{2\pi} F\!\left(k \mapsto \sum'_{p \in \mathbb{Z}^2} \varphi_k(\mathrm{rot2D}\;\theta\;(a^* \cdot \mathrm{a2Vec}\; p.1\; p.2))\right) d\theta,$$
     and moreover the right-hand side is **equal to the full `O(2)`-averaged triangular-lattice Palm expectation** (proved as an explicit accompanying lemma `lattice_palm_so2_eq_o2` using the reflection symmetry `J (a2Vec m n) = a2Vec (m + n) (-n)`).

### Zero New Kernel Arithmetic Required
Stage 4 requires **ZERO** new `decide +kernel` numerical certificates! It builds purely analytically on Stage 3's unconditional certificate and existing Mathlib + frozen `LJ2DAnalyticBridgeAndUniqueness` lemmas.

---

## 2. Stage 3 Upstream Interface Contract (Required Export in `FinalUnconditionalTheorem.lean`)

Stage 3's `Lean/FinalUnconditionalTheorem.lean` MUST export (in addition to `lj2d_unconditional_exact_crystallization` and `lj2d_unconditional_periodic_global_uniqueness`):

```lean
theorem lj2d_unconditional_strict_certificate :
    ∃ z : LJMod36Operators.Blocks,
      LJMod36Operators.Solves LJEwaldConstants.CposVal LJEwaldConstants.CnegVal z ∧
      MeasureTheory.Integrable (LJMod36Operators.fhat_LJ LJEwaldConstants.CposVal LJEwaldConstants.CnegVal z) ∧
      (∀ ξ : Point2, 0 ≤ LJMod36Operators.fhat_LJ LJEwaldConstants.CposVal LJEwaldConstants.CnegVal z ξ) ∧
      (∀ u : Point2,
        LJMod36Operators.f_LJ LJEwaldConstants.CposVal LJEwaldConstants.CnegVal z u =
          ∫ ξ : Point2, LJMod36Operators.fhat_LJ LJEwaldConstants.CposVal LJEwaldConstants.CnegVal z ξ *
            Real.cos (2 * Real.pi * inner ℝ u ξ)) ∧
      (∀ x : Point2, x ≠ 0 →
        LJMod36Operators.f_LJ LJEwaldConstants.CposVal LJEwaldConstants.CnegVal z ((LJMod36PoissonDeriv.ℓ⁻¹) • x) ≤
          ljPotential ‖x‖) ∧
      (∀ x : Point2, x ≠ 0 →
        (∀ n : LJMod36Spectral.Node, ‖x‖ ^ 2 ≠ (n.val : ℝ) * LJMod36PoissonDeriv.aStar ^ 2) →
        LJMod36Operators.f_LJ LJEwaldConstants.CposVal LJEwaldConstants.CnegVal z ((LJMod36PoissonDeriv.ℓ⁻¹) • x) <
          ljPotential ‖x‖) ∧
      (-(1 / 2 : ℝ) * LJMod36Operators.f_LJ LJEwaldConstants.CposVal LJEwaldConstants.CnegVal z 0 =
        e_tri Z_A2_6 Z_A2_12)
```

(Equivalently, `lj2d_unconditional_bochner_excess` follows in 5 lines from `lj2d_unconditional_strict_certificate` + `LJPeriodicUniquenessBridge.bochner_lj_rescaled_excess_ge`.) Note that `FinalUnconditionalTheorem.lean` imports no Stage 4 module.

---

## 3. Rigorous Proof Architecture (4 Steps, Zero Holes)

### Step 1 — Off-Shell Excess Floor, Clean-1 `C` / Clean-2 `G`, Packing & Energy Split (`LJFiniteExcessAndPacking.lean`)

1. **Strict off-shell excess floor `c(R₀, δ) > 0`**:
   - Extract `z` from `lj2d_unconditional_strict_certificate`. Define the radial primal excess for `r > 0`:
     `Δ(r) := ljPotential r - f_LJ CposVal CnegVal z ((ell⁻¹ * r) • e₁)` (using `e₁ := EuclideanSpace.single 0 1`, radial symmetry of `f_LJ` via `f_LJ u = f_LJ (‖u‖ • e₁)`).
   - **Continuity on `(0, ∞)`**: `ljPotential` is continuous on `(0, ∞)` and `f_LJ ((ell⁻¹ * r) • e₁)` is continuous on `(0, ∞)` (directly from `LJMod36Operators.JR_differentiable` on `0 < s` or `continuous_f_LJ` via dominated convergence on cosine Fourier inversion!).
   - **Global upper bound on `f_LJ` → near-zero blowup of `Δ`** (3-line proof): From cosine Fourier inversion + `0 ≤ fhat_LJ ξ` + `Integrable fhat_LJ`:
     $$|f_{\mathrm{LJ}}(u)| \le \int_{\mathbb{R}^2} f_{\mathrm{LJ}}^{\wedge}(\xi)\,d\xi = f_{\mathrm{LJ}}(0) = -2 e_{\mathrm{tri}} \quad (\forall u \in \mathbb{R}^2).$$
     Since `ljPotential r = r⁻¹² - 2 r⁻⁶ → +∞` as `r → 0⁺`, choose `r_min ∈ (0, a_star / 2)` explicitly (e.g. `r_min` with `r_min⁻¹² - 2 r_min⁻⁶ ≥ 1 + |f_LJ 0|`) so `Δ(r) ≥ 1` for all `r ∈ (0, r_min]`.
   - **Compact off-shell minimum**: Define
     `K(R₀, δ) := Set.Icc r_min R₀ ∩ {r : ℝ | ∀ n : Node, |r - a_star * Real.sqrt n.val| ≥ δ}`.
     Since `K(R₀, δ)` is closed and bounded (hence `IsCompact`), if `K(R₀, δ) = ∅` take `c := 1`; if `K(R₀, δ).Nonempty`, `Δ` is continuous and strictly positive on `K(R₀, δ)` (since `r ∈ K` implies `r > 0` and `∀ n : Node, r^2 ≠ n.val * a_star^2`), hence attains a minimum `c_K > 0`. Set `c(R₀, δ) := min 1 c_K > 0`.
2. **Theorem 4.1 (`lj2d_unconditional_pair_excess_concentration`)**:
   - By `LJPeriodicUniquenessBridge.bochner_lj_rescaled_excess_ge` (which sums unordered pairs `{i, j}`, i.e. `1/2` of ordered pairs `(i, j)` with `i ≠ j`!):
     $$\frac{1}{2} \sum_{\substack{i, j : \mathrm{Fin}\; N \\ i \ne j}} \Delta(\|X i - X j\|) \le \mathrm{ljEnergy}(X) - N \cdot e_{\mathrm{tri}} = N \eta_N.$$
   - Since `Δ ≥ 0` everywhere and `Δ(‖X i - X j‖) ≥ c(R₀, δ)` on every bad ordered pair `(i, j)`,
     $$\#(\text{bad ordered pairs}) \le \frac{2 N \eta_N}{c(R_0, \delta)}.$$
3. **Clean-1 `C` & Clean-2 `G` Decomposition**:
   - Fix `R₁ ≥ 2 * a_star` and `0 < δ ≤ min (a_star / 100) (1 / 100)`.
   - Define the bad-endpoint set `B₁ : Finset (Fin N) := {i | ∃ j ≠ i, IsBadPair X (2 * R₁) δ i j}` and the **clean-1 set** `C : Finset (Fin N) := B₁ᶜ`.
   - Each `i ∈ B₁` contributes at least one bad ordered pair `(i, j)`, so `|B₁| ≤ #(bad ordered pairs) ≤ 2 N η_N / c(2 R₁, δ)`.
   - **Global separation of `C`**: For any `i ∈ C` and **ANY** `j : Fin N` with `j ≠ i` (whether `j ∈ C` OR `j ∈ B₁`!!), if `‖X i - X j‖ < a_star - δ` then since `a_star - δ < 2 R₁` and `n.val ≥ 1` for every `n : Node`, `|‖X i - X j‖ - a_star √n| ≥ a_star - ‖X i - X j‖ > δ`, so `(i, j)` would be bad, contradicting `i ∉ B₁`! Therefore:
     $$\forall i \in C,\; \forall j \ne i,\quad \|X i - X j\| \ge a^* - \delta \ge \frac{97}{100} > \frac{a^*}{2}.$$
   - **Global pairwise-disjoint disk packing on `C`** (`δ`-independent universal bound): The open disks `{B(X i, (aStar - δ)/2) | i ∈ C}` are pairwise disjoint in `Point2` with `(aStar - δ) / 2 ≥ aStar / 4`. By 2D area packing, for ANY `x : Point2`, `r ≥ 0`, and ALL `0 < δ ≤ min (aStar / 100) (1 / 100)`:
     $$\#\{i \in C \mid \|X i - x\| \le r\} \le K_{\mathrm{pack}}(r) := \left\lceil \left(\frac{4 r}{\mathrm{aStar}} + 1\right)^2 \right\rceil.$$
     Notice `K_pack(r)` is **strictly independent of `δ`**!
   - **Clean-2 set `G ⊆ C`**: Define `G := {i ∈ C | ∀ j ∈ B₁, R₁ < ‖X i - X j‖}`.
     - Every `j ∈ B₁` has at most `K_pack(R₁)` elements of `C` within distance `R₁`, so
       $$|G^c| = |B₁| + |C \setminus G| \le (1 + K_{\mathrm{pack}}(R_1)) |B_1| \le \frac{2 (1 + K_{\mathrm{pack}}(R_1))}{c(2 R_1, \delta)} N \eta_N.$$
     - **Exact Full-Configuration Neighborhood Identity**:
       $$\forall i \in G,\quad \{j : \mathrm{Fin}\; N \mid \|X j - X i\| \le R_1\} = \{j \in C \mid \|X j - X i\| \le R_1\}!$$
4. **Dyadic Annulus Tail Bounds & Clean-1 Average Energy Inequality**:
   - Define `e_i^{(C)} := ∑ j ∈ C.erase i, ljPotential ‖X i - X j‖`.
   - **Dyadic packing sum lemma** (`dyadic_inverse_sixth_bound`): For any finite `b`-separated set `P ⊆ Point2`, any center `x : Point2`, and any lower cutoff `ρ ≥ b/2` with `∀ y ∈ P, ρ ≤ ‖y - x‖`:
     Partition `P` into dyadic shells `2^k ρ ≤ ‖y - x‖ < 2^{k+1} ρ` (`k : ℕ`). Shell `k` has at most `((4 * 2^k ρ / b) + 1)^2 ≤ C_0 (2^k ρ / b)^2` points, each contributing `‖y - x‖⁻⁶ ≤ (2^k ρ)⁻⁶`. Summing `∑_{k=0}^∞ (4/64)^k = 16/15` gives an explicit constant `C_dyad(b) > 0` such that
     $$\sum_{y \in P} \|y - x\|^{-6} \le C_{\mathrm{dyad}}(b) \cdot \rho^{-4}!$$
   - **Cross-term lower bound (`C`–`B₁`)**: Using `∀ r > 0, ljPotential r ≥ -2 * r⁻⁶` and `‖X i - X j‖ ≥ b ≥ 97/100` for `i ∈ C, j ∈ B₁`, applying `dyadic_inverse_sixth_bound` at `ρ = b` gives a universal constant `C_pack > 0` (independent of `R₁, δ, N`) with `∑_{i ∈ C} ljPotential ‖X i - X j‖ ≥ -C_pack` for every `j ∈ B₁`.
   - **Far-field absolute tail bound (`C`–`C`, `‖X j - X i‖ > R₁`)**: Since `R₁ ≥ 2 a* > 1`, for `r > R₁` we have `0 < r⁻¹² < r⁻⁶`, hence `|ljPotential r| ≤ 2 * r⁻⁶`. Applying `dyadic_inverse_sixth_bound` at `ρ = R₁` gives an explicit universal constant `C_far > 0` (independent of `R₁, δ, N`) with
     $$\forall i \in C,\quad \sum_{\substack{j \in C \\ \|X j - X i\| > R_1}} |\mathrm{ljPotential}\; \|X i - X j\|| \le C_{\mathrm{far}} \cdot R_1^{-4}.$$
   - **Exact Energy Split on `C` and `B₁`**:
     $$\mathrm{ljEnergy}(X) = \frac{1}{2} \sum_{i \in C} e_i^{(C)} + \sum_{i \in C, j \in B_1} \mathrm{ljPotential}\;\|X i - X j\| + \mathrm{ljEnergy}(X|_{B_1}).$$
     Apply Stage 3's `lj2d_unconditional_exact_crystallization` to the restriction `X|_{B₁}` (handling `B₁ = ∅` explicitly as `0 ≥ 0 * e_tri`): `ljEnergy (X|_{B₁}) ≥ |B₁| * e_tri`. Since `|C| + |B₁| = N`, the `|B₁| * e_tri` terms cancel identically:
     $$\frac{1}{N} \sum_{i \in C} \left(e_i^{(C)} - 2 e_{\mathrm{tri}}\right) \le 2 \eta_N + 2 C_{\mathrm{pack}} \frac{|B_1|}{N}.$$

---

### Step 2 — Case A Algebraic Gap, Case B Compactness Snapping, Vacancy Penalty & Theorem 4.2 (`LJLocalRigidityAndVacancy.lean`)

Work uniformly on every `i ∈ C` with local shifted finset `S_i := {X j - X i | j ∈ C, ‖X j - X i‖ ≤ R₁}`. All pairwise distances in `S_i` lie within `δ` of `a_star * √(Node)` and are `≥ b := a_star - δ ≥ 97/100`.

1. **Case A — No near-equilateral triangle at `0` in `S_i`**:
   - Define `HasNearEquilateral S δ := ∃ u ∈ S, ∃ v ∈ S, |‖u‖ - a_star| ≤ δ ∧ |‖v‖ - a_star| ≤ δ ∧ |‖u - v‖ - a_star| ≤ δ`.
   - **4-neighbor algebraic contradiction** (mirrors `LJ2DAnalyticBridgeAndUniqueness.lean:688-702`, zero trigonometry):
     If `0` had 4 distinct neighbors `u₁, u₂, u₃, u₄ ∈ S_i` in `[a* - δ, a* + δ]` with no near-equilateral triangle, then every pair `u_a ≠ u_b` has `‖u_a - u_b‖ ≥ √3 a* - δ` (since `2 ∉ mod36Residues` and `‖u_a - u_b‖ ≤ 2(a* + δ) ≤ 2 R₁`). Then
     $$0 \le \|u_1 + u_2 + u_3 + u_4\|^2 = 4 \sum_{k=1}^4 \|u_k\|^2 - \sum_{1 \le a < b \le 4} \|u_a - u_b\|^2 \le 16(a^* + \delta)^2 - 6(\sqrt{3} a^* - \delta)^2 < 0$$
     for `δ ≤ min (a*/100) (1/100)` (`16(1.01)^2 - 6(√3 - 0.01)^2 < -1.4 < 0`)!
   - **Uniform lower bound on `e_i^{(C)}`**: Hence `0` has at most `3` neighbors in `C` with `‖X j - X i‖ ≤ a* + δ` (each contributing `≥ -1` since `ljPotential r ≥ -1` everywhere!), and EVERY remaining `j ∈ C.erase i` satisfies `‖X j - X i‖ ≥ √3 a* - δ > √3 b` (even for `‖X j - X i‖ > R₁ ≥ 2 a* > √3 b`!). Applying the `b`-rescaled `separated_tail_sum_bound` (reused from `LJ2DAnalyticBridgeAndUniqueness` via `open private` or clean public restatement) yields directly for ALL `δ ≤ min (a*/100) (1/100)` and ALL `R₁ ≥ 2 a*`:
     $$e_i^{(C)} \ge -3 - \frac{4}{b^6 (\sqrt{3} - 1/2)^4} > -5.32 > 2 e_{\mathrm{tri}} + \frac{1}{5}$$
     (using `LJ2DAnalyticBridgeAndUniqueness.e_tri_lt_neg_thirteen_fourths`, so `2 e_tri + 1/5 < -6.3 < -5.32`, margin `> 0.98`!). Zero Case A far-field error needed!

2. **Case B — Compactness-by-Contradiction Snapping Lemma (`near_equilateral_compactness_snap`)**:
   - **Exact `O(2)` frame lemma**: For any exact equilateral triangle `(0, u, v)` with `‖u‖ = ‖v‖ = ‖u - v‖ = aStar`, lift the linear map `L x := (x 0 - x 1 / √3) • (aStar⁻¹ • u) + (2 x 1 / √3) • (aStar⁻¹ • v)` (from `LJ2DAnalyticBridgeAndUniqueness.lean:950-967`) to a genuine **`Q : Point2 ≃ₗᵢ[ℝ] Point2`** via `LinearIsometry.toLinearIsometryEquiv` (using `Module.finrank ℝ Point2 = 2`), satisfying `Q (aStar • a2Vec m n) = (m : ℝ) • u + (n : ℝ) • v` for all `m, n : ℤ`!
   - **Compactness snapping theorem**: For EVERY `R₁ ≥ 2 * aStar` and EVERY `η > 0`, there exists `δ_snap > 0` (`δ_snap ≤ min (aStar / 100) (1 / 100)`) such that for EVERY finite set `S : Finset Point2` with `0 ∈ S`, `S ⊆ closedBall 0 R₁`, `|S| ≤ K_pack(R₁)`, `HasNearEquilateral S δ_snap`, and every distinct `z₁, z₂ ∈ S` within `δ_snap` of `aStar * √(Node)`:
     there exist `Q : Point2 ≃ₗᵢ[ℝ] Point2` and an **injective** map `y : S → ℤ × ℤ` with `y ⟨0, _⟩ = (0, 0)` and
     $$\forall z \in S,\quad \|z - Q(\mathrm{aStar} \cdot \mathrm{a2Vec}\; (y\; z).1\; (y\; z).2)\| < \eta!$$
   - **Proof (pure Mathlib compactness, ~60 lines)**: Suppose false for `(R₁, η)`. For each `n : ℕ`, take counterexample `S_n` with `δ_n = min (aStar / 100) (1 / 100) / (n + 1)`. By pigeonhole on `|S_n| ∈ {3, ..., K_pack(R₁)}`, extract a subsequence of constant cardinality `k`, enumerate `S_n` as `p_n : Fin k → closedBall 0 R₁` with `p_n 0 = 0`, `(p_n 1, p_n 2)` the near-equilateral pair. By compactness of `Fin k → closedBall 0 R₁`, extract a convergent subsequence `p_{φ(n)} → p : Fin k → Point2`. Since `‖p_{φ(n)} r - p_{φ(n)} s‖ ≤ 2 R₁`, only finitely many `Node` shells satisfy `aStar * √(m.val) ≤ 2 R₁ + 1`; hence in the limit: `p 0 = 0`, `‖p 1‖ = ‖p 2‖ = ‖p 1 - p 2‖ = aStar`, and for all `r ≠ s`, `‖p r - p s‖ ≥ aStar` (so `p` is injective) and `‖p r - p s‖^2 = (q : ℝ) * aStar^2` for some `m : Node` with `q := m.val.toNat` (`0 < q` since `1 ≤ m.val`). Apply public `LJ2DAnalyticBridgeAndUniqueness.equilateral_triangle_forces_a2_sublattice` to `Set.range p` and the exact `Q : Point2 ≃ₗᵢ[ℝ] Point2` to write `p r = Q (aStar • a2Vec (y r).1 (y r).2)` with `y` injective and `y 0 = (0, 0)`. For large `n`, `‖p_{φ(n)} r - p r‖ < η` for all `r : Fin k`, contradiction!

3. **Snapped Energy Lower Bound & Strict Vacancy Penalty**:
   - Define `a2BallFinset (R : ℝ) : Finset (ℤ × ℤ)` (all `(m, n) ∈ ℤ × ℤ` with `‖aStar • a2Vec m n‖ ≤ R`) and `a2BallNonzero (R : ℝ) := (a2BallFinset R).erase (0, 0)`.
   - Define the positive vacancy floor for ALL `R > 0`:
     $$\mu(R) := \left(\{1\} \cup (\mathrm{a2BallNonzero}\; R).\mathrm{image}\; (\lambda p \Rightarrow |\mathrm{ljPotential}\;\|\mathrm{aStar} \cdot \mathrm{a2Vec}\; p.1\; p.2\||)\right).\min' \dots > 0$$
     (strictly positive directly from `LJ2DAnalyticBridgeAndUniqueness.a2_pair_potential_strictly_neg` + `LJEwaldConstants.a_star_ge_98_100`, valid even when `R < aStar`!).
   - Since `b := aStar - δ ≥ 97 / 100` for ALL `0 < δ ≤ min (aStar / 100) (1 / 100)`, `ljPotential` is Lipschitz on `[97 / 100, ∞)` with the **`δ`-independent universal constant** `L_V := 12 * (100 / 97 : ℝ) ^ 13 + 12 * (100 / 97 : ℝ) ^ 7`:
     - For EVERY Case B particle `i ∈ C` snapped within `η` to `y : S_i ↪ ℤ × ℤ`:
       - Every nonzero `p ∈ y '' S_i` has `ljPotential ‖aStar • a2Vec p.1 p.2‖ < 0` (`a2_pair_potential_strictly_neg`), so omitting any sites outside `y '' S_i` only **increases** the sum relative to the full convergent lattice sum `∑'_{p ≠ 0} ljPotential ‖aStar • a2Vec p.1 p.2‖ = 2 * e_tri`!
       - Therefore:
         1. For EVERY Case B particle `i ∈ C`: `e_i^{(C)} ≥ 2 e_tri - C_far * R₁⁻⁴ - K_pack(R₁) * L_V * η`.
         2. If `S_i` has a **vacancy** in `B_R(0)`, i.e. `∃ p₀ ∈ a2BallNonzero R, p₀ ∉ Set.range y`, then omitting `p₀` adds `-ljPotential ‖aStar • a2Vec p₀.1 p₀.2‖ ≥ μ(R) > 0`, giving:
            $$e_i^{(C)} \ge 2 e_{\mathrm{tri}} + \mu(R) - C_{\mathrm{far}} R_1^{-4} - K_{\mathrm{pack}}(R_1) L_V \eta!$$

4. **Markov Concentration with Fixed Geometric Failure Event → Theorems 4.2(a) & 4.2(b)**:
   - Fix target `(R, ε)` ONCE (independent of `τ, R₁, δ`!). Define the fixed geometric good predicates `HasCollarBijection X_N R ε i` (and for non-shell `R`, `HasNonShellBijection X_N R ε i`), and let `BadGeom N := {i : Fin N | ¬ HasCollarBijection X_N R ε i}`.
   - Let `gap := min (1/5) (μ(R)) > 0`. Given ANY arbitrary `τ > 0` (using strictly `δ`-independent `C_far`, `K_pack(R₁)`, `L_V` — zero parameter circularity!):
     1. Choose `R₁ ≥ max (2 * aStar) (R + 2)` large enough that `C_far * R₁⁻⁴ ≤ min (τ * gap / 16) (gap / 4)`.
     2. Choose `η > 0` small enough that `η < min ε (aStar / 4)` (for non-shell `R`, also `η < dist_to_nearest_a2_shell R` so no snapped point can cross `∂B_R(0)`) AND `K_pack(R₁) * L_V * η ≤ min (τ * gap / 16) (gap / 4)`.
     3. Obtain `δ := δ_snap(R₁, η) > 0` from `near_equilateral_compactness_snap`.
   - Define `D := G ∩ BadGeom N ⊆ C`. For EVERY `i ∈ D` (since `i ∈ G`, `S_i = (X_N - x_i) ∩ closedBall 0 R₁` identically!):
     - Either `i` is Case A (`e_i^{(C)} - 2 e_tri ≥ 1/5 ≥ gap / 2`) OR `i` is Case B with a vacancy in `a2BallNonzero R` (`e_i^{(C)} - 2 e_tri ≥ μ(R) - gap / 2 ≥ gap / 2`)!
       (Because if `i ∈ G` is Case B with NO vacancy in `a2BallNonzero R`, then every `p ∈ a2BallFinset R` lies in `Set.range y`, giving the exact injective bijection `φ : a2BallFinset R ≃ S` with `‖(X_N (φ p) - X_N i) - Q (aStar • a2Vec p.1 p.2)‖ < η < ε`! And every `j : Fin N` with `‖X_N j - X_N i‖ ≤ R - ε` lies in `S_i` (since `R - ε < R₁`), snaps to `p` with `‖aStar • a2Vec p.1 p.2‖ < (R - ε) + η < R`, so `j ∈ S`; conversely every `j ∈ S` has `‖X_N j - X_N i‖ < R + η < R + ε`! For non-shell `R`, choosing `η < min_p |‖aStar • a2Vec p.1 p.2‖ - R|` ensures `S = {j : Fin N | ‖X_N j - X_N i‖ ≤ R}` identically!)
     - Meanwhile EVERY `i ∈ C \ D` (indeed every `i ∈ C`) satisfies `e_i^{(C)} - 2 e_tri ≥ -τ * gap / 8`.
   - Splitting `∑_{i ∈ C} (e_i^{(C)} - 2 e_tri)` strictly into `D` (each `≥ gap / 2`) vs `C \ D` (each `≥ -τ * gap / 8`), and combining with `|BadGeom N| ≤ |Gᶜ| + |D|`, gives for all `N ≥ 1`:
     $$\frac{|\mathrm{BadGeom}\; N|}{N} \le \frac{|G^c|}{N} + \frac{|D|}{N} \le \frac{|G^c|}{N} + \frac{2}{gap} \left(2 \eta_N + 2 C_{\mathrm{pack}} \frac{|B_1|}{N} + \frac{\tau \cdot gap}{8}\right).$$
   - Since `η_N → 0` implies `|B₁|/N → 0` and `|Gᶜ|/N → 0`, eventually `|BadGeom N| / N < τ`! Since `τ > 0` was arbitrary, `|BadGeom N| / N → 0`, i.e. the good fraction tends to `1`!

---

### Step 3 — Empirical Palm / Local Observable Weak Convergence (`LJEmpiricalPalmConvergence.lean`)

- **Support cutoff**: From `∀ k : Fin m, HasCompactSupport (φ k)`, choose `R > 0` such that `∀ k x, R - 1 < ‖x‖ → φ k x = 0` (so `supp(φ k) ⊆ ball 0 (R - 1)`!).
- **Uniform compact box for `F`**: Since `|a2BallFinset R|` is finite and `φ k` is continuous with compact support (`|φ k x| ≤ M_φ`), for EVERY particle `i` satisfying `HasCollarBijection X_N R ε i` (with `0 < ε < 1/2`):
  - Every `j : Fin N` with `φ k (X_N j - X_N i) ≠ 0` satisfies `‖X_N j - X_N i‖ ≤ R - 1 < R - ε`, hence `j ∈ S`!
  - Conversely, every `p : ℤ × ℤ` with `φ k (Q (a* • a2Vec p.1 p.2)) ≠ 0` satisfies `‖a* • a2Vec p.1 p.2‖ ≤ R - 1 < R`, hence `p ∈ a2BallFinset R`!
  - Therefore BOTH `∑_{j : Fin N} φ k (X_N j - X_N i)` AND `∑'_{p : ℤ × ℤ} φ k (Q (a* • a2Vec p.1 p.2))` are finite sums over the **SAME index set `a2BallFinset R`**, and BOTH vectors lie in the **common compact box** `[-M_box, M_box]^m` where `M_box := (a2BallFinset R).card * M_φ`!
  - By uniform continuity of `F` on `[-M_box, M_box]^m` and uniform continuity of `φ k` on `closedBall 0 (R + 1)`, for any `η_obs > 0`, choosing `ε > 0` small enough ensures for EVERY good `i` and EVERY `θ ∈ ℝ`:
    $$\left| F\!\left(k \mapsto \sum_j \varphi_k(\mathrm{rot2D}\;\theta\;(X_N j - X_N i))\right) - F\!\left(k \mapsto \sum'_{p} \varphi_k(\mathrm{rot2D}\;\theta\;(Q_i (a^* \cdot \mathrm{a2Vec}\; p.1\; p.2)))\right) \right| < \frac{\eta_{\mathrm{obs}}}{2}!$$
- **Theorem 4.3(a)**: Plug `θ = 0`, use `O(2)`-invariance of `F` on `a* Λ_tri`, bound non-good `i` by `2 M_F * |BadGeom N| / N → 0`.
- **Theorem 4.3(b)**:
  - Using `Complex.orthonormalBasisOneI.repr` and `linear_isometry_complex`, classify every `Q : Point2 ≃ₗᵢ[ℝ] Point2` as either `rot2D α` or `reflX.trans (rot2D α)` (Mathlib convention: `(reflX.trans (rot2D α)) x = rot2D α (reflX x)`, where `reflX (x, y) = (x, -y)`).
  - Prove the involution `reflX (a2Vec m n) = a2Vec (m + n) (-n)` directly from `LJ2DAnalyticBridgeAndUniqueness.a2Vec` (`⟨m + n/2, n √3 / 2⟩ ↦ ⟨(m+n) + (-n)/2, (-n) √3 / 2⟩`), so `reflX '' a2Set aStar = a2Set aStar`!
  - Thus for EVERY `Q : Point2 ≃ₗᵢ[ℝ] Point2`, there exists `α : ℝ` such that `∑'_p φ k (rot2D θ (Q (aStar • a2Vec p.1 p.2))) = ∑'_p φ k (rot2D (θ + α) (aStar • a2Vec p.1 p.2))`!
  - Truncating `tsum` to finite `a2BallFinset R` makes the `θ`-integrand continuous (hence `Continuous.intervalIntegrable` on `[0, 2π]`) and `2π`-periodic (`Function.Periodic.intervalIntegral_add_eq`), so the lattice integral is independent of `Q_i ∈ O(2)` and equals the `O(2)`-average!
  - Averaging over `i : Fin N` and bounding the `o(1)` bad fraction by `2 M_F * |BadGeom N| / N → 0` proves `lj2d_unconditional_palm_so2_averaged`!

---

## 4. Frozen Module DAG, Shared Interface (`LJStage4Defs.lean`) & Acceptance Gate

### Frozen Shared Interface (`Lean/LJStage4Defs.lean`)
`LJStage4Defs.lean` freezes:
- `a2Pt (p : ℤ × ℤ) : Point2 := LJMod36PoissonDeriv.aStar • a2Vec p.1 p.2`
- `a2BallFinset (R : ℝ) : Finset (ℤ × ℤ)` (`p ∈ a2BallFinset R ↔ ‖a2Pt p‖ ≤ R`) and `a2BallNonzero R := (a2BallFinset R).erase (0, 0)`
- `rot2D (θ : ℝ) : Point2 ≃ₗᵢ[ℝ] Point2` and `reflX : Point2 ≃ₗᵢ[ℝ] Point2`
- `K_pack (r : ℝ) : ℕ := Nat.ceil ((4 * r / LJMod36PoissonDeriv.aStar + 1) ^ 2)` (universal, `δ`-independent!)
- `IsBadPair (X : Fin N → Point2) (R₀ δ : ℝ) (i j : Fin N) : Prop`
- `HasCollarBijection (X : Fin N → Point2) (R ε : ℝ) (i : Fin N) : Prop` and `HasNonShellBijection (X : Fin N → Point2) (R ε : ℝ) (i : Fin N) : Prop`
- `CleanEnergyData` (the exact interface passed from `LJFiniteExcessAndPacking` into `LJLocalRigidityAndVacancy`):
  ```lean
  structure CleanEnergyFamily (X : ∀ N : ℕ, Fin N → Point2) where
    C_far : ℝ
    hC_far_pos : 0 < C_far
    -- For every R₁ ≥ 2 * aStar and every 0 < δ ≤ min (aStar / 100) (1 / 100),
    -- produce clean-1 C(N), clean-2 G(N) ⊆ C(N) and vanishing error seq err(N) → 0:
    C : ∀ (R₁ δ : ℝ) (N : ℕ), Finset (Fin N)
    G : ∀ (R₁ δ : ℝ) (N : ℕ), Finset (Fin N)
    G_subset_C : ∀ R₁ δ N, G R₁ δ N ⊆ C R₁ δ N
    -- Exact full-configuration neighborhood equality for i ∈ G:
    G_ball_eq_C_ball : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
      ∀ N (i : Fin N), i ∈ G R₁ δ N →
        ∀ j : Fin N, ‖X N j - X N i‖ ≤ R₁ → j ∈ C R₁ δ N
    -- Global separation of C from ALL other particles (including B₁):
    C_sep : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
      ∀ N (i : Fin N), i ∈ C R₁ δ N → ∀ j : Fin N, j ≠ i → aStar - δ ≤ ‖X N i - X N j‖
    -- 2R₁ near-shell condition for all pairs in C:
    C_near_shell : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
      ∀ N (i j : Fin N), i ∈ C R₁ δ N → j ∈ C R₁ δ N → i ≠ j → ‖X N i - X N j‖ ≤ 2 * R₁ →
        ∃ m : LJMod36Spectral.Node, |‖X N i - X N j‖ - aStar * Real.sqrt (m.val : ℝ)| < δ
    -- δ-independent ball cardinality bound on C:
    C_card_le : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
      ∀ N (x : Point2) (r : ℝ), 0 ≤ r →
        ((C R₁ δ N).filter (fun i => ‖X N i - x‖ ≤ r)).card ≤ K_pack r
    -- Uniform R₁⁻⁴ far-field tail bound on C (independent of δ and N):
    C_far_tail : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
      ∀ N (i : Fin N), i ∈ C R₁ δ N →
        ∑ j ∈ (C R₁ δ N).filter (fun j => R₁ < ‖X N j - X N i‖), |ljPotential ‖X N i - X N j‖| ≤
          C_far * R₁ ^ (-4 : ℝ)
    -- Clean-1 average energy bound (with vanishing RHS as N → ∞) and |Gᶜ|/N → 0:
    avg_excess_tendsto : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
      ∃ rhs : ℕ → ℝ, Filter.Tendsto rhs Filter.atTop (nhds 0) ∧
        ∀ N : ℕ, 1 ≤ N →
          (∑ i ∈ C R₁ δ N, ((∑ j ∈ (C R₁ δ N).erase i, ljPotential ‖X N i - X N j‖) - 2 * e_tri Z_A2_6 Z_A2_12)) / (N : ℝ) ≤ rhs N
    G_compl_tendsto : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
      Filter.Tendsto (fun N => (((G R₁ δ N)ᶜ : Finset (Fin N)).card : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)
  ```

### Acyclic Module Architecture (Zero Cycle with Stage 3!)
Stage 4 adds 5 files:

```
  LJStage4Defs.lean             (shared predicates, rot2D, reflX, a2BallFinset, CleanEnergyFamily)
   ┌────┼───────────────┐
   ▼    ▼               ▼
LJFiniteExcessAndPacking.lean   LJLocalRigidityAndVacancy.lean   LJEmpiricalPalmConvergence.lean
   └────┬───────────────┘               │
        └───────────────┬───────────────┘
                        ├── FinalUnconditionalTheorem.lean
                        ▼       (instantiates all hypotheses & exports all 5 theorems)
        FinalStage4CrystallizationTheorem.lean
```

| Module | Exclusive Ownership |
|---|---|
| `Lean/LJStage4Defs.lean` | `a2Pt`, `a2BallFinset`, `a2BallNonzero`, `rot2D`, `reflX`, `K_pack`, `IsBadPair`, `HasCollarBijection`, `HasNonShellBijection`, `CleanEnergyFamily` structure |
| `Lean/LJFiniteExcessAndPacking.lean` | Excess floor `c(R₀, δ)`, **Theorem 4.1**, `C`/`G` sets, `K_pack`, dyadic annulus tail `C_pack`/`C_far`, clean-1 energy split instantiating `CleanEnergyFamily` |
| `Lean/LJLocalRigidityAndVacancy.lean` | Case A algebraic bound (`> -5.32`), exact `O(2)` frame, compactness snapping, `μ(R)` vacancy penalty, parametric **Theorems 4.2(a) & 4.2(b)** from `CleanEnergyFamily` |
| `Lean/LJEmpiricalPalmConvergence.lean` | `reflX (a2Vec m n) = a2Vec (m+n) (-n)`, `O(2)` classification via `linear_isometry_complex`, parametric **Theorems 4.3(a) & 4.3(b)** + `lattice_palm_so2_eq_o2` from `HasCollarBijection` convergence |
| `Lean/FinalStage4CrystallizationTheorem.lean` | Instantiates all parametric theorems with Stage 3's `lj2d_unconditional_strict_certificate`, re-exports Stage 3's 2 theorems + Stage 4's 5 unconditional theorems |

### Acceptance & Verification Contract (`Lean/verify_all.sh`)
- Register all 5 Stage 4 modules in `Lean/verify_all.sh` (keeping Stage 3's 28-module list intact as a prefix).
- Compile every module with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`.
- Enforce zero forbidden tokens, `dep_skews = 0`, and transitive Lean-Environment axiom audit (`[propext, Classical.choice, Quot.sound]` ONLY) on every public `.thmInfo` across all 33 production modules.
- Explicit type-check smoke script asserting the exact signatures of all 10 flagship unconditional theorems (Stage 3's 3 + Stage 4's 7) with ZERO extra hypotheses.
