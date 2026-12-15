# Design Spec: Sufficiency Proof & Lean 4 Formalization of Joshi–Nguyen Conjecture 9.1 (All $m \ge 1$)

## 1. Target Conjecture (Verbatim Primary Source)

Primary source: Badal Joshi & Tung D. Nguyen, *Substrate hypergraph cycles: unique steady states and persistence for every enzyme assignment; oscillations enabled by enzyme sharing*, `arXiv:2611.02523v1` (2026-11-02), Section 9, Conjecture 9.1 (`hypcycle.tex`, lines 2589–2595):

> **Conjecture 9.1.** On a transformation cycle realized by HMM modules, with enzyme-free reactions allowed, some positive rate constants and some positive compatibility class admit a trajectory that does not converge to the positive steady state of that class if and only if some enzyme catalyzes at least two reactions but not all of them.

### Scope
- **Phase 1 deliverable (this design)**: Complete Lean `v4.36.0` proof of the **entire open "if" direction for ALL $m \ge 1$ and ALL enzyme assignments $\sigma$**, plus exact `∃!` existence-and-uniqueness of the positive steady state in every positive compatibility class of the transformation cycle, connected directly to `Chemlib.Kinetics.ReactionNetwork`, `massActionVF`, `PosCompatClass`, `IsPosEquilibrium`, and `Chemlib.Dynamics.IsGlobalForwardSolution`.

## 2. Faithful Lean 4 Model & Frozen Signatures (`CycleNetwork.lean`)

### 2.1 Species, Complexes, Reactions
Fix cycle length $m \ge 1$, enzyme count $r \ge 0$, and enzyme assignment $\sigma : \mathrm{Fin}\, m \to \mathrm{Option}\, (\mathrm{Fin}\, r)$ (`none` = enzyme-free reaction, `some a` = catalyzed by $E_a$).
- **Species type** `CycleSpecies m r`: inductive with 3 constructors (`Fintype`, `DecidableEq`):
  - `sub (i : Fin m)` ($X_i$), `enz (a : Fin r)` ($E_a$), `cmp (i : Fin m)` ($C_i$).
- **Complexes** `CycleComplex m`: `reactant (i : Fin m)`, `interm (i : Fin m)`, `product (i : Fin m)`. Note: `ReactionNetwork` in `Chemlib/Kinetics/Network.lean` does not require `complexVec` to be injective (`HasDistinctComplexes` is not required for `massActionVF` or `PosCompatClass`); for $m=1$ (`product 0 = reactant 0`) or $m=2$, `massActionVF_eq_sum` sums per reaction channel and reproduces the exact mass-action ODE.
- **Reactions** `CycleRxn m`: `bind (i : Fin m)`, `unbind (i : Fin m)`, `cat (i : Fin m)`.
- **Network** `cycleNetwork (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r)) : ReactionNetwork (CycleSpecies m r) (CycleComplex m) (CycleRxn m)`.

### 2.2 Frozen Target Theorem Statement (`PosCompatClass` is a predicate!)
```lean
theorem joshi_nguyen_conjecture_9_1_sufficiency
    (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (hshared : ∃ a : Fin r,
      2 ≤ (Finset.univ.filter fun i => σ i = some a).card ∧
      (Finset.univ.filter fun i => σ i = some a).card < m) :
    ∃ (k : Rates (CycleRxn m)),
      PosRates k ∧
      ∃ (xStar : CycleSpecies m r → ℝ),
        (cycleNetwork m r hm σ).IsPosEquilibrium k xStar ∧
        (∀ y, (cycleNetwork m r hm σ).PosCompatClass xStar y →
          (cycleNetwork m r hm σ).IsPosEquilibrium k y → y = xStar) ∧
        ∃ (x₀ : CycleSpecies m r → ℝ) (x : ℝ → CycleSpecies m r → ℝ),
          (cycleNetwork m r hm σ).PosCompatClass xStar x₀ ∧
          IsGlobalForwardSolution ((cycleNetwork m r hm σ).massActionVF k) x₀ x ∧
          (∀ t ≥ 0, (cycleNetwork m r hm σ).PosCompatClass xStar (x t)) ∧
          ¬ Filter.Tendsto x Filter.atTop (nhds xStar)
```
Bonus theorem in `CycleNetwork.lean`:
```lean
theorem cycleNetwork_existsUnique_posEquilibrium
    (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (k : Rates (CycleRxn m)) (hk : PosRates k)
    (x₀ : CycleSpecies m r → ℝ) (hx₀ : IsPos x₀) :
    ∃! xStar, (cycleNetwork m r hm σ).PosCompatClass x₀ xStar ∧
      (cycleNetwork m r hm σ).IsPosEquilibrium k xStar
```

## 3. Mathematical Proof Architecture

### 3.1 Conservation Laws, Existence/Uniqueness, Global Flow & Reduced Coordinates (`CycleNetwork.lean`)
1. **Linear conservation laws & stoichiometric subspace basis**:
   - $S(u) := \sum_{i : \mathrm{Fin}\, m} (u(\mathrm{sub}\, i) + u(\mathrm{cmp}\, i))$,
   - $T_a(u) := u(\mathrm{enz}\, a) + \sum_{i : \sigma i = \mathrm{some}\, a} u(\mathrm{cmp}\, i)$.
   - Basis of `stoichSubspace` (dimension $2m - 1$, covering all $m \ge 1$): all $m$ vectors `rxnVec (bind i)` ($i \in \mathrm{Fin}\, m$) together with the $m - 1$ sums `rxnVec (bind i) + rxnVec (cat i)` ($i.1 < m - 1$), which equal $X_{i+1} - X_i$ and span the zero-sum substrate subspace. Eliminating intermediates and substrates leaves each $e_a$ uniquely determined by $T_a$. Thus `(cycleNetwork m r hm σ).PosCompatClass xStar y ↔ IsPos y ∧ S y = S xStar ∧ ∀ a, T_a y = T_a xStar`.
2. **Global forward existence & positive invariance**:
   Implement self-contained `bounded_global` and `positive_of_scaled_solution` in `CycleNetwork.lean` (mirroring `Papers/ComplexBalancedGAC/MassActionODE.lean` without importing its `private` lemmas or requiring `IsComplexBalanced`). Conservation $S(u) + \sum_a T_a(u) = \sum x_i + \sum e_a + 2 \sum c_i$ plus positivity gives uniform coordinate bound $0 < u_s(t) \le M_0 := S(x_0) + \sum_a T_a(x_0)$. With `Pi` sup-norm (`pi_norm_le_iff_of_nonneg`) take `ContDiffBump` inner radius `M₀ + 1`; if using Euclidean norm take `(2 * m + r : ℝ) * M₀ + 1`. This keeps the cutoff equal to `1` for all $t \ge 0$.
3. **Existence & Uniqueness of positive steady state in every positive class**:
   With $A_a = \sum_{\sigma_i = \mathrm{some}\, a} 1/k_i$, upper endpoint $\lambda_{\max} = \min \{ T_a / A_a : A_a > 0 \}$ (or $+\infty$ if all $A_a = 0$), $\lambda \mapsto \sum_i (x_i(\lambda) + c_i(\lambda))$ is continuous, strictly increasing, tends to $0$ as $\lambda \to 0^+$ and to $+\infty$ as $\lambda \to \lambda_{\max}^-$, giving unique $\lambda \in (0, \lambda_{\max})$ with $S(\lambda) = S(x_0)$ by IVT + strict monotonicity.
4. **Reduced coordinates** `RedIdx m := Fin (m - 1) ⊕ Fin m` (for $m \ge 1$; Euclidean space `EuclideanSpace ℝ (RedIdx m)` of dimension $2m - 1$):
   - `Sum.inl i` ($i : \mathrm{Fin}\, (m - 1)$) indexes $x_i$ ($i < m - 1$); `Sum.inr j` ($j : \mathrm{Fin}\, m$) indexes $c_j$.
   - Affine embedding $\iota_{S,T} : \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{RedIdx}\, m) \to (\mathrm{CycleSpecies}\, m\, r \to \mathbb{R})$ recovers $x_{m-1} = S - \sum_{i < m-1} x_i - \sum_j c_j$ and $e_a = T_a - \sum_{\sigma_j = \mathrm{some}\, a} c_j$; linear projection $\pi : (\mathrm{CycleSpecies}\, m\, r \to \mathbb{R}) \to \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{RedIdx}\, m)$ extracts $(x_0, \dots, x_{m-2}, c_0, \dots, c_{m-1})$.
   - $\Omega_{S,T} := \iota_{S,T}^{-1}(\{y : \mathrm{IsPos}\, y\})$ is open and bounded (`IsBounded Ω`, so `IsCompact (closure Ω)`).
   - `reducedVF` is $C^1$ (polynomial), conjugates trajectories bijectively with `massActionVF` on `PosCompatClass`, and `HasFDerivAt reducedVF (Matrix.toEuclideanCLM (reducedJacobian ...)) uStar`.

### 3.2 Abstract Lyapunov–Baire Non-Convergence Theorem (`LyapunovInstability.lean`)
Let `ι` be a finite `Fintype` with `DecidableEq ι`, `E := EuclideanSpace ℝ ι`.
Let `F : E → E` be `ContDiff ℝ 1 F`, `Ω : Set E` open and bounded (`Bornology.IsBounded Ω`), `uStar ∈ Ω`, `F uStar = 0`, `J : Matrix ι ι ℝ` with `HasFDerivAt F (Matrix.toEuclideanCLM J) uStar`.
Assume:
1. For every `u₀ ∈ Ω`, there exists a global forward solution `u : ℝ → E` of `F` starting at `u₀` with `∀ t ≥ 0, u t ∈ Ω` (i.e. `IsGlobalForwardSolution F u₀ u ∧ ∀ t ≥ 0, u t ∈ Ω`).
2. There exist `P : Matrix ι ι ℝ` symmetric (`P.transpose = P`), `α > 0`, and `v : E` such that:
   - `∀ y : E, inner ℝ y (Matrix.toEuclideanCLM (J.transpose * P + P * J) y) ≥ α * ‖y‖ ^ 2`,
   - `0 < inner ℝ v (Matrix.toEuclideanCLM P v)`.

**Conclusion**: `∃ u₀ ∈ Ω, ∃ u : ℝ → E, IsGlobalForwardSolution F u₀ u ∧ (∀ t ≥ 0, u t ∈ Ω) ∧ ¬ Filter.Tendsto u Filter.atTop (nhds uStar)`.

**Simplified Proof (single global bump on $\overline{\Omega}$, zero tubular neighborhood / first-exit!)**:
1. Pick $R > 0$ so `closure Ω ⊆ Metric.closedBall 0 R`. Let `bump : ContDiffBump (0 : E) := ⟨R, R + 1, ...⟩`, and define globally Lipschitz bounded cutoff field `G (y : E) := bump y • F y`.
   - Every forward solution of `F` staying in `Ω` is ALSO a forward solution of `G` (since `G = F` on `closure Ω`), and `G` is globally $L$-Lipschitz on all of `E` (by `ContDiff.lipschitzWith_of_hasCompactSupport`)!
   - By Grönwall (`dist_le_of_trajectories_ODE_of_mem` / `ODE_solution_unique_of_mem_Icc`), for any $t \ge 0$, `‖Φ t a - Φ t b‖ ≤ exp (L * t) * ‖a - b‖`, so `a ↦ Φ t a` is continuous on `Ω`.
2. Pick $\delta > 0$ so `closedBall uStar δ ⊆ Ω` and on `closedBall uStar δ`, `‖fderiv ℝ F u - Matrix.toEuclideanCLM J‖ ≤ α / (4 * (‖Matrix.toEuclideanCLM P‖ + 1))`.
   By `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` on `g u := F u - Matrix.toEuclideanCLM J u`, for any two solutions $u_1, u_2$ staying in `closedBall uStar δ` for all $t \ge 0$, $z(t) = u_2(t) - u_1(t)$ and $h(t) = \langle z(t), P z(t) \rangle$ satisfy $h'(t) \ge \frac{\alpha}{2} \|z(t)\|^2$ (using `P.transpose = P` to combine the cross terms).
3. Suppose for contradiction every $u_0 \in \overline{B_{\delta/2}(u^*)}$ has $\Phi(t, u_0) \to u^*$.
   Let $K_n := \{u_0 \in \overline{B_{\delta/2}(u^*)} : \forall t \ge (n : \mathbb{R}),\; \Phi(t, u_0) \in \overline{B_\delta(u^*)}\}$.
   - Each $K_n$ is closed in the complete metric space `Subtype (closedBall uStar (δ / 2))` (`BaireSpace`), and their union covers it.
   - Hence some $K_N$ has nonempty relative interior `V` in `closedBall uStar (δ / 2)`. Since `ball uStar (δ / 2)` is dense in `closedBall uStar (δ / 2)` (radial contraction $(1-\theta) x + \theta u^*$), `V ∩ ball uStar (δ / 2)` is nonempty; pick `x₀` in it, and pick ambient `r > 0` with `ball x₀ r ⊆ K_N ∩ ball uStar (δ / 2)`.
4. Let $w_0 := \Phi(N, x_0)$.
   - Case $N = 0$: take $\eta_0 := r$, $w_0 = x_0$, and for every $w \in B_{\eta_0}(w_0) \subseteq K_0$, $\Phi(t, w) \in \overline{B_\delta(u^*)}$ for all $t \ge 0$.
   - Case $N > 0$: let $\eta_0 := r e^{-L N} / 2 > 0$. For any $w \in B_{\eta_0}(w_0)$, solve the globally Lipschitz bounded backward ODE $\dot{y} = -G(y)$ on $[0, N]$ with $y(0) = w$.
     Since $\gamma(s) := \Phi(N - s, x_0)$ stays in $\Omega$ where $G = F$, $\gamma$ also solves $\dot{\gamma} = -G(\gamma)$ on $[0, N]$ (using `HasDerivWithinAt` at endpoints $0, N$) with $\gamma(0) = w_0$ and $\gamma(N) = x_0$.
     By global Grönwall for $-G$ on $[0, N]$: $\|y(N) - x_0\| \le e^{L N} \|w - w_0\| < r/2 < r$, so $x := y(N) \in B_r(x_0) \subseteq K_N$!
     Now the time-reversed curve $t \mapsto y(N - t)$ solves $\dot{u} = G(u)$ on $[0, N]$ with $u(0) = x$. Since the genuine forward solution $\Phi(\cdot, x)$ stays in $\Omega$ where $G = F$, it ALSO solves $\dot{u} = G(u)$ on $[0, N]$ with $u(0) = x$. By uniqueness of $G$-solutions on $[0, N]$, $\Phi(N, x) = y(0) = w$, which in particular proves $w \in \Omega$ and gives the global forward $F$-solution $t \mapsto \Phi(N + t, x)$ starting at $w$ that stays in $\overline{B_\delta(u^*)}$ for ALL $t \ge 0$!
5. Choose $w_1 = w_0$ and $w_2 = w_0 + \mu v \in B_{\eta_0}(w_0)$ ($\mu > 0$ small). Then $h(t) = \langle \Phi(t, w_2) - \Phi(t, w_1), P(\Phi(t, w_2) - \Phi(t, w_1)) \rangle$ satisfies $h(0) > 0$, $h'(t) \ge \frac{\alpha c_0}{2} > 0 \implies h(T) \to +\infty$, contradicting $h(T) \le (\|P\|_{\mathrm{op}} + 1)(2\delta)^2$. $\square$

### 3.3 Pure Matrix Lifting & Base Case (`MatrixLifting.lean`)
Pure Mathlib module (zero dependency on `CycleNetwork.lean` or `LyapunovInstability.lean`):
1. `IsLyapunovWitness (J P : Matrix ι ι ℝ) : Prop := P.transpose = P ∧ (∃ α > 0, ∀ y : EuclideanSpace ℝ ι, α * ‖y‖^2 ≤ inner ℝ y (Matrix.toEuclideanCLM (J.transpose * P + P * J) y)) ∧ (∃ v : EuclideanSpace ℝ ι, 0 < inner ℝ v (Matrix.toEuclideanCLM P v))`.
2. **Congruence / Similarity invariance**: If `U : Matrix ι₂ ι₁ ℝ` is invertible (`U * Uinv = 1 ∧ Uinv * U = 1`), `IsLyapunovWitness J₁ P₁` implies `IsLyapunovWitness (U * J₁ * Uinv) (Uinv.transpose * P₁ * Uinv)`.
3. **Affine perturbation lemma** (for enzyme-excess decoupling): If `IsLyapunovWitness J P`, then for any matrix `K`, `∃ M₀ > 0, ∀ M ≥ M₀, IsLyapunovWitness (J + (1 / M) • K) P`.
4. **Exact $2 \times 2$ fast-block Lyapunov matrix**:
   For any $\lambda > 0$ and $F(\lambda) = \begin{pmatrix} -2\lambda & 1 \\ 2\lambda & -2 \end{pmatrix}$, define
   $$P_F(\lambda) := -\frac{1}{8\lambda(\lambda+1)} \begin{pmatrix} 4\lambda^2 + 2\lambda + 4 & 4\lambda^2 + 2 \\ 4\lambda^2 + 2 & 4\lambda^2 + 2\lambda + 1 \end{pmatrix}.$$
   Exact algebraic identity: `P_F.transpose = P_F` and `F.transpose * P_F + P_F * F = 1` (`field_simp; ring`)!
5. **Abstract block-shear lifting lemma**:
   For finite types `ι_s` (slow) and `Fin 2` (fast), given fixed matrices `A, B_m1, B_0, C, D_0` independent of `ε`, `λ > 0`, `F := F(λ)`, `J_small := A - B_m1 * F⁻¹ * C`, if `IsLyapunovWitness J_small P₀`, then `∃ ε₀ > 0, ∀ ε ∈ (0, ε₀], IsLyapunovWitness (block [[A, ε⁻¹ • B_m1 + B_0], [C, ε⁻¹ • F + D_0]]) (P ε)`.
   Proof: shear `T := block [[1, -B_m1 * F⁻¹], [0, 1]]`, `T⁻¹ := block [[1, B_m1 * F⁻¹], [0, 1]]`, conjugate to `block [[J_small, E₁₂], [C, ε⁻¹ • F + E₂₂]]`, take `P̃ := blockDiag P₀ P_F(λ)`, Young's inequality gives coercivity for small `ε`, pull back via `T`.
6. **Base case $5 \times 5$ rational/integer certificate**:
   Exact $5 \times 5$ matrix `J0` of $(1,1,0)$ at `x=(1/2, 50, 10), e=1/20, λ=50, k⁻=(1/2, 1/2, 1/2), k=(5/2, 100, 5)`, explicit exact rational symmetric `P0` with `J0ᵀ * P0 + P0 * J0 = 1` (checked by clearing denominators over `ℤ` or exact `ℚ`/`ℝ` arithmetic with `norm_num`) and `0 < P0 0 0` (`e₀ᵀ P0 e₀ > 0`), yielding `IsLyapunovWitness J0 P0`.

### 3.4 Cycle Lifting & Final Assembly (`LyapunovLifting.lean` & `JoshiNguyenConj91.lean`)
- `LyapunovLifting.lean` (imports `CycleNetwork` + `MatrixLifting`):
  1. Rotation invariance (`σ ∘ rot`) via explicit invertible tangent-space transition matrix `U = π_new ∘ R ∘ ι_old_lin`.
  2. Enzyme relabeling invariance (`Option.map e ∘ σ`).
  3. Binary fast-step insertion (`m - 1 → m`, inserting label `b ∈ {none, some 0}` at index `0` for `m ≥ 4`): verifies exact block decomposition `A, B_m1, B_0, C, D_0` independent of `ε` and applies `MatrixLifting.block_shear_lifting`.
  4. Binary induction on `m ≥ 3` starting from base case `(1, 1, 0)` (note: `hshared` implies `3 ≤ m` by `omega`, handling `m = 1, 2` vacuously; if `#{1} ≥ 3` delete a `1`, else delete a `0`, rotate deleted index to `0`).
  5. Enzyme-excess decoupling (`Option (Fin 1)` $\to$ `Option (Fin r)`): given `a₀ : Fin r` with `2 ≤ #{i | σ i = some a₀} < m`, define the binary assignment `σ̃ : Fin m → Option (Fin 1)` by `σ̃ i := if σ i = some a₀ then some 0 else none`. Keep `x*, c*, e_{a₀}*, k⁻, k` fixed from the `σ̃` witness; for every `a ≠ a₀` set `e_a* = M > 0`, and for every `i` with `σ i = some a` (`a ≠ a₀`) set `k_i⁺ = k̃_i⁺ / M` (keeping `k_i⁺ = k̃_i⁺` when `σ i = some a₀` or `σ i = none`). Then `k_i⁺ e_{σ i}* = k̃_i⁺ e_{σ̃ i}*` identically, so `(x*, e*, c*)` is an exact positive equilibrium of `σ`, and its reduced Jacobian satisfies `J_σ(M) = J_{σ̃} + (1 / M) • K` where `K` (independent of `M`) collects only the `k̃_i⁺ x_i* δe_a` partial derivatives for `σ i = some a` (`a ≠ a₀`). Apply `MatrixLifting.isLyapunovWitness_affine_perturbation`.
- `JoshiNguyenConj91.lean` (imports `CycleNetwork`, `LyapunovLifting`, `LyapunovInstability`):
  Connects `hasLyapunovWitness_of_shared` + `HasFDerivAt reducedVF (toCLM (reducedJacobian ...))` + `exists_nonconvergent_of_lyapunov_clm` + `ι_{S,T}` trajectory lift to prove `joshi_nguyen_conjecture_9_1_sufficiency`.

## 4. Clean Build Procedure

All new Lean files live under `Conjectures/EnzymeCRNT/`. Every file MUST begin with `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`, and MUST use the exact namespace matching its module name `Conjectures.EnzymeCRNT.<Mod>`:
- `Conjectures.EnzymeCRNT.LyapunovInstability` (imports `Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension`, `Mathlib.Analysis.ODE.ExistUnique`, `Chemlib.Dynamics.Flow`)
- `Conjectures.EnzymeCRNT.CycleNetwork` (imports `Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension`, `Mathlib.Analysis.ODE.ExistUnique`, `Chemlib.Kinetics.Network`, `Chemlib.Kinetics.MassAction`, `Chemlib.Dynamics.Flow`)
- `Conjectures.EnzymeCRNT.MatrixLifting` (imports `Mathlib.Analysis.CStarAlgebra.Matrix`)
- `Conjectures.EnzymeCRNT.LyapunovLifting` (imports `Conjectures.EnzymeCRNT.CycleNetwork`, `Conjectures.EnzymeCRNT.MatrixLifting`)
- `Conjectures.EnzymeCRNT.JoshiNguyenConj91` (imports `Conjectures.EnzymeCRNT.CycleNetwork`, `Conjectures.EnzymeCRNT.LyapunovLifting`, `Conjectures.EnzymeCRNT.LyapunovInstability`)

**Verification Commands**
```bash
cd "$(git rev-parse --show-toplevel)"
export LEAN_NUM_THREADS=2
lake build +Chemlib.Dynamics.Flow
mkdir -p .lake/build/lib/lean/Conjectures/EnzymeCRNT
for mod in LyapunovInstability CycleNetwork MatrixLifting LyapunovLifting JoshiNguyenConj91; do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o ".lake/build/lib/lean/Conjectures/EnzymeCRNT/${mod}.olean" \
    "Conjectures/EnzymeCRNT/${mod}.lean"
done
# Inspect transitive axioms directly via Lean (must be standard axioms only)
lake env lean --stdin <<'EOF'
import Conjectures.EnzymeCRNT.CycleNetwork
import Conjectures.EnzymeCRNT.JoshiNguyenConj91
#print axioms Conjectures.EnzymeCRNT.CycleNetwork.cycleNetwork_existsUnique_posEquilibrium
#print axioms Conjectures.EnzymeCRNT.JoshiNguyenConj91.joshi_nguyen_conjecture_9_1_sufficiency
EOF
```
