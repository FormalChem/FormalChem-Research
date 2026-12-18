# A Pure-Kernel Derivation of Two-Dimensional Untruncated Physical $(12,6)$ Lennard–Jones Crystallization

*A self-contained mathematical reading guide to the Lean 4 formalization suite documented in [`README.md`](../README.md) and the full manuscript [`paper/main.tex`](../paper/main.tex) — written so that a physicist, chemist, or mathematician can trace the entire proof architecture and anchor every major theorem to its exact Lean 4 declaration without opening the proof assistant.*

---

## Executive Summary

A classical open problem in mathematical physics and theoretical chemistry asks for the free-density ground-state energy per particle and local crystalline structure of the two-dimensional untruncated physical $(12,6)$ Lennard–Jones potential $V_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6}$. Unlike purely repulsive or completely monotone potentials, $V_{\mathrm{LJ}}$ is a *difference* of two completely monotone functions whose Laplace density changes sign, and the minimization is taken at **free density** with no volume constraint.

This formalization suite proves four unconditional two-dimensional theorems and one exact closed-form one-dimensional companion theorem completely inside the pure **Lean 4.36.0** type-checking kernel across **33 production modules** (**26,728 lines**, **1,488 non-internal Lean-Environment public theorems**, **224 public data definitions**), passing **10/10 exact zero-extra-hypothesis flagship signature checks** against the three standard foundational axioms $\{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ only, with **zero `ofReduceBool`**, `dep_skews = 0`, and **zero external numerical oracles in the trusted computing base**:

1. **Universal bulk energy lower bound and exact thermodynamic limit** (`FinalUnconditionalTheorem.lj2d_unconditional_exact_crystallization`): for every $N \ge 1$ and every injective configuration $X \subset \mathbb{R}^2$, $E_{\mathrm{LJ}}(X)/N \ge e_{\mathrm{tri}} = -Z_{A_2}(6)^2 / (2\,Z_{A_2}(12)) = -3.3821234786\ldots$, with $\lim_{N\to\infty} E_{\mathrm{LJ}}^*(N)/N = e_{\mathrm{tri}}$ attained asymptotically by finite clusters of the equilibrium triangular lattice $a^* A_2$.
2. **Unconditional strict periodic global uniqueness** (`FinalUnconditionalTheorem.lj2d_unconditional_periodic_global_uniqueness`): every periodic configuration $\mathcal{P} \subset \mathbb{R}^2$ (rank-2 period lattice, arbitrary motif size $M \ge 1$) of energy per particle $e_{\mathrm{tri}}$ is a Euclidean image of $a^* A_2$, with no a priori restriction on pair distances or lattice spacing.
3. **Unconditional quantitative finite-$N$ structural crystallization and empirical Palm weak convergence** (`FinalStage4CrystallizationTheorem.lean`, 7 flagship theorems): along *every* asymptotically optimal sequence $E_{\mathrm{LJ}}(X_N)/N \to e_{\mathrm{tri}}$ (writing $\eta_N := E_{\mathrm{LJ}}(X_N)/N - e_{\mathrm{tri}} \to 0$), for every fixed $R_0 > 0$ and $\delta > 0$, ordered off-shell pairs $\mathcal{B}(X_N; R_0, \delta) := \{(i,j) : i \ne j,\ |x_i - x_j| \le R_0,\ \forall m \in \mathcal{N},\ ||x_i - x_j| - a^*\sqrt{m}| \ge \delta\}$ occur at rate $O_{R_0,\delta}(N\eta_N) = o(N)$ (taking $R_0 \ge a^*$ enforces hard-core exclusion $|x_i - x_j| \ge a^* - \delta$ except for $o(N)$ exceptional particles), a $1 - o(1)$ fraction of particles have local neighborhoods converging uniformly with exact site-by-site bijection (zero vacancies, zero interstitials) to rigid copies of $a^* A_2$ on every non-shell ball and on every arbitrary-radius ball up to an $\varepsilon$-collar, and the empirical Palm functional converges to the rooted $O(2)$-invariant triangular-lattice Palm distribution—directly for $O(2)$-orbit-invariant bounded continuous cylinder observables and after $SO(2)$ rotational averaging for general bounded continuous cylinder observables (with the lattice $SO(2)$-average equal to its full $O(2)$-average).
4. **Exact closed-form one-dimensional companion theorem** (`LJ1DExactZeroGap.lj1d_exact_lower_bound`): $E_1(X)/N \ge -\zeta(6)^2/\zeta(12) = -715/691$ proved unconditionally without any interval arithmetic via an explicit degree-13 rational band-limited spectrum.

---

## 1. Physical Problem, Lattice Equilibrium, and Obstructions

### 1.1 The free-density crystallization problem

Measuring distance in units of the pair-potential minimum $2^{1/6}\sigma$ and energy in units of the well depth $\epsilon$, the untruncated physical $(12,6)$ Lennard–Jones potential is (`LJBochnerKernel.ljPotential`, [`Lean/LJBochnerKernel.lean`](../Lean/LJBochnerKernel.lean)):
$$V_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6} \qquad (r > 0, \quad V_{\mathrm{LJ}}(1) = -1).$$
For an injective $N$-point configuration $X = \{x_1, \dots, x_N\} \subset \mathbb{R}^2$, the total interaction energy and $N$-particle infimum are (`LJBochnerKernel.ljEnergy`):
$$E_{\mathrm{LJ}}(X) = \sum_{1 \le i < j \le N} V_{\mathrm{LJ}}\bigl(|x_i - x_j|\bigr), \qquad E_{\mathrm{LJ}}^*(N) = \inf_{|X|=N} E_{\mathrm{LJ}}(X).$$
On the $a$-scaled triangular lattice $a A_2$ where $A_2 = \{m(1,0) + n(\tfrac12, \tfrac{\sqrt{3}}{2}) : m, n \in \mathbb{Z}\}$ and $q(m,n) = m^2 + mn + n^2$, the energy per particle is a quadratic in $t = a^{-6}$:
$$e(a) = \frac{1}{2}\bigl(Z_{A_2}(12)\,a^{-12} - 2\,Z_{A_2}(6)\,a^{-6}\bigr) = e_{\mathrm{tri}} + \frac{\bigl(Z_{A_2}(12)\,a^{-6} - Z_{A_2}(6)\bigr)^2}{2\,Z_{A_2}(12)} \ge e_{\mathrm{tri}},$$
where the two Epstein sums $Z_{A_2}(6) = \sum_{(m,n)\ne(0,0)} q(m,n)^{-3} = 6\zeta(3)L(3,\chi_{-3})$ and $Z_{A_2}(12) = \sum_{(m,n)\ne(0,0)} q(m,n)^{-6} = 6\zeta(6)L(6,\chi_{-3})$ fix the unique equilibrium scale and bulk energy per particle:
$$a^* = \left(\frac{Z_{A_2}(12)}{Z_{A_2}(6)}\right)^{1/6} = 0.9901936362873551871\ldots, \qquad e_{\mathrm{tri}} = -\frac{Z_{A_2}(6)^2}{2\,Z_{A_2}(12)} = -3.3821234786110663020\ldots,$$
with fundamental area factor $b = \sqrt{3}/2$, length scale $\ell = \sqrt{b}\,a^*$ ($\ell^2 = b(a^*)^2 = 0.8491235647\ldots$), and equilibrium density $\rho^* = 1/\ell^2 = 1.1776848995\ldots$

### 1.2 Why universal optimality and local cell methods do not settle $(12,6)$ Lennard–Jones

In scaled coordinates $r = \ell |x|$, the pair potential admits the exact Laplace representation (`LJMod36AtomicCert.lj_laplace_integral_exact`, [`Lean/LJMod36AtomicCert.lean`](../Lean/LJMod36AtomicCert.lean)):
$$V_{\mathrm{LJ}}(\ell |x|) = \int_0^\infty \tilde{w}(\alpha)\,e^{-\pi\alpha |x|^2}\,\mathrm{d}\alpha, \qquad \tilde{w}(\alpha) = C_{\mathrm{pos}}\,\alpha^5 - C_{\mathrm{neg}}\,\alpha^2,$$
with $C_{\mathrm{pos}} = \pi^6 / (120\,\ell^{12}) \approx 21.37433585$ and $C_{\mathrm{neg}} = \pi^3 / \ell^6 \approx 50.64504222$. Because $\tilde{w}(\alpha)$ is negative on $(0, \alpha_0)$ and positive on $(\alpha_0, \infty)$ where $\alpha_0 = (C_{\mathrm{neg}}/C_{\mathrm{pos}})^{1/3} \approx 1.33315743$, $V_{\mathrm{LJ}}$ is **not** completely monotone: at fixed density, universal optimality of $A_2$ minimizes $\sum r^{-12}$ and $\sum r^{-6}$ separately, so it *maximizes* the attractive term $-2\sum r^{-6}$, pushing the two inequalities in opposite directions. Moreover, free density removes any volume constraint.

Companion numerical diagnostics in [`paper/main.tex`](../paper/main.tex) (which do **not** enter any proof dependency chain) further confirm that Theil's pressure-compensated Delaunay cell functional admits an explicit flat-triangle counterexample $(1,1,2)$ at $m=6$ (excess $-0.10267$), while a finite-basis `float64` two-point Fourier linear program in three dimensions leaves a gap of $0.52050$ below $e_{\mathrm{HCP}} = -8.611071$.

---

## 2. Prior Literature, Scholarly Demarcation, Scope, and Trust Boundary

### 2.1 Relationship to OpenAI (2026) and Colbrook (2026)

- **OpenAI (26 September 2026)** (*An atomic certificate for triangular-lattice universal optimality*, OpenAI Math Preprint #090) established unit-density universal optimality of $A_2$ for completely monotone potentials using a modulo-36 atomic Gaussian interpolation operator formalized in Lean 4 (excluding the periodic equality case, which was addressed separately by Faulhuber and Petersen, 2026).
- **Matthew J. Colbrook (31 October 2026)** (Department of Applied Mathematics and Theoretical Physics, University of Cambridge; *"The bulk energy of the planar Lennard–Jones potential"*, [Zenodo record 23835694](https://zenodo.org/records/23835694), public preprint pending peer review and independent verification) adapted the atomic Gaussian interpolation family of OpenAI (2026) to the sign-changing Laplace density of the planar $(12,6)$ potential and obtained the free-density bulk energy lower bound and thermodynamic limit via external computer-assisted interval-arithmetic verification programs and Fourier positivity inequalities.

Our proof employs the same core analytic skeleton inherited from OpenAI (2026) and appearing in Colbrook (2026)—specifically the modulo-36 admissible residue set, the two damping rates $H, h$, the finite periodic plus non-periodic tail basis, a two-region tail split sharing the split points $14.5$ and $23$, and the Poisson-scaling derivative identity fixing $f(0)$—and makes **no claim of originality** for those shared architectural ingredients.

Developed independently, this formalization suite advances both the **trusted computing base** and the **scope of theorems proved**:

1. **100% pure Lean 4.36.0 kernel verification (zero external numerical TCB):** Rather than placing external interval-arithmetic scripts inside the trusted computing base, every constant evaluation (via Jacobi theta Poisson summation and Ewald splitting), operator norm, matrix inverse, Banach contraction, $L^1$ Poisson summation, origin slope bound, $257$-box finite half-cell enclosure, and factored sine tail barrier is verified inside the Lean 4.36.0 kernel against `{propext, Classical.choice, Quot.sound}` only. Two external zero-oracle Python interval verifiers built on **independent interval-arithmetic engines** ([`scripts/19_phase1a_rigorous_iv_verifier.py`](../scripts/19_phase1a_rigorous_iv_verifier.py) using 55-digit / 186-bit `mpmath` outward-rounded interval arithmetic vs. [`scripts/23_independent_dyadic_iv_crosscheck.py`](../scripts/23_independent_dyadic_iv_crosscheck.py) using 200-bit pure-integer dyadic arithmetic, sharing the Lean-source parsing/transcription helper and cross-comparing their exported outputs) sit strictly **outside** the TCB as external cross-checks.
2. **Unconditional strict periodic global uniqueness:** Proved in full inside the pure Lean 4.36.0 kernel for arbitrary periodic point sets of any motif size $M \ge 1$, without assuming a priori pair-distance classes or lattice spacing.
3. **Unconditional quantitative finite-$N$ local configuration and empirical Palm crystallization (plus exact 1D companion):** Proved in full inside the pure Lean 4.36.0 kernel along every asymptotically optimal sequence $(X_N)$, alongside the closed-form one-dimensional theorem $-715/691$.

### 2.2 Honest scope and boundaries

- **Macroscopic polycrystalline grains and $o(N)$ defects:** The local orientation $Q_i \in O(2)$ in the finite-$N$ local crystallization theorems is allowed to depend on the reference site $i$. Consequently, the theorems explicitly permit finite-$N$ asymptotically optimal configurations to consist of **multiple macroscopic polycrystalline grains** of distinct orientations together with **$o(N)$ boundary and grain-boundary defects (an $o(1)$ fraction)**. No claim is made that an individual finite-$N$ global ground state forms a globally rigid, defect-free monocrystal across the entire plane; global monocrystalline rigidity and sharp $O(\sqrt{N})$ Wulff surface-energy asymptotics remain open problems.
- **Rooted empirical Palm convergence:** Shifting $X_N$ to place a reference particle at the origin ($0 \in X_N - x_i$) yields a rooted empirical Palm distribution that is neither $E(2)$-translation-invariant nor automatically $O(2)$-invariant without rotational averaging. Accordingly, our theorems explicitly distinguish **direct convergence** for bounded continuous cylinder functionals invariant along the triangular-lattice $O(2)$ orbit from **convergence after $SO(2)$ rotational averaging** for general bounded continuous cylinder functionals to the rooted $O(2)$-invariant triangular-lattice Palm distribution.
- **Non-theorem diagnostics:** The 40-digit finite-block scan over 239 sample points for $(2m,m)$ potentials at $m \in \{4, 5, 7, 8, 10\}$ carries no tail proof and asserts no lower bound; likewise, the Delaunay search at $m=6$ and the 3D `float64` LP diagnostic are purely numerical observations outside the proof dependency chain.

---

## 3. Proof Architecture and Module Dependency Map

The 33 production Lean 4.36.0 modules divide into five coupled functional groups feeding the two unconditional 2D flagship entry points, together with the self-contained 1D exact zero-gap module:

```mermaid
flowchart TD
    FND["Group 1: Foundations, Bochner Kernel & 1D Exact Theorem (5 modules, 209 thms): LJBochnerKernel, LJMod36AtomicCert, LJ2DExplicitCertSoundness, LJ2DAnalyticBridgeAndUniqueness, LJ1DExactZeroGap"]
    IV["Group 2: 160-bit Kernel IV & Ewald Constants (5 modules, 290 thms): LJKernelIV, LJA2ThetaPoisson, LJEwaldConstants, LJEwaldData, LJEwaldSpectral"]
    OPS["Group 3: Mod-36 Spectrum, 21D+Tail Contraction & L1 Poisson (6 modules, 727 thms + 224 defs): LJMod36Spectral, LJMod36Operators, LJOperatorWitnessData, LJOperatorNumericCert, LJMod36PoissonDeriv, LJMod36RawPoissonBridge"]
    CERT["Group 4: Kernel Boxes, Sine Barriers & Bulk/Periodic Assembly (12 modules, 150 thms): LJBoxCerts (Common, CollapsedData, Shard0..Shard6: 40 origin + 257 boxes), LJSineBarrier, LJPeriodicUniquenessBridge, FinalUnconditionalTheorem"]
    FIN["Group 5: Finite-N Local & Empirical Palm Crystallization (5 modules, 112 thms): LJStage4Defs, LJFiniteExcessAndPacking, LJLocalRigidityAndVacancy, LJEmpiricalPalmConvergence, FinalStage4CrystallizationTheorem"]

    FND --> IV
    FND --> OPS
    FND --> CERT
    FND --> FIN
    IV -->|"LJKernelIV, LJA2ThetaPoisson, LJEwaldConstants, LJEwaldData, LJEwaldSpectral"| OPS
    OPS -->|"LJMod36Spectral imported by LJEwaldConstants"| IV
    IV --> CERT
    OPS --> CERT
    IV --> FIN
    OPS --> FIN
    CERT --> FIN
```

At the individual module level, imports form a strictly acyclic DAG (built in topological order by [`Lean/verify_all.sh`](../Lean/verify_all.sh)): specifically, [`Lean/LJEwaldConstants.lean`](../Lean/LJEwaldConstants.lean) (Group 2) imports `LJMod36Spectral` (Group 3, line 5) before feeding into the remaining Group 3–5 modules.

---

## 4. Step-by-Step Mathematical Derivation

### 4.1 Pillar 1 — Bochner reduction, Laplace split, and the modulo-36 atomic system

**Bochner reduction.** For a rescaled radial minorant $f_{\mathrm{LJ}} : \mathbb{R}^2 \to \mathbb{R}$ with nonnegative integrable Fourier transform $\widehat{f_{\mathrm{LJ}}} \ge 0$ satisfying $f_{\mathrm{LJ}}(u) = \int_{\mathbb{R}^2} \widehat{f_{\mathrm{LJ}}}(\xi)\cos(2\pi\langle u, \xi\rangle)\,\mathrm{d}\xi$ and $f_{\mathrm{LJ}}(\ell^{-1} x) \le V_{\mathrm{LJ}}(|x|)$ for all $x \ne 0$, rescaling $u_i = \ell^{-1} x_i$ yields the exact excess identity (`LJBochnerKernel.bochner_lj_lower_bound_rescaled`, `LJPeriodicUniquenessBridge.bochner_lj_rescaled_excess_ge`):
$$\frac{E_{\mathrm{LJ}}(X)}{N} - \left(-\frac{1}{2}f_{\mathrm{LJ}}(0)\right) = \frac{1}{2N}\sum_{i \ne j}\Bigl(V_{\mathrm{LJ}}(|x_i - x_j|) - f_{\mathrm{LJ}}\bigl(\ell^{-1}(x_i - x_j)\bigr)\Bigr) + \frac{1}{2N}\int_{\mathbb{R}^2} \widehat{f_{\mathrm{LJ}}}(\xi)\left|\sum_{j=1}^N e^{-2\pi i \langle u_j, \xi\rangle}\right|^2 \mathrm{d}\xi \ge 0.$$
Whenever $-\tfrac12 f_{\mathrm{LJ}}(0) = e_{\mathrm{tri}}$, this simultaneously proves the universal energy lower bound and turns any energy excess $\eta_N = E_{\mathrm{LJ}}(X)/N - e_{\mathrm{tri}}$ into a direct upper bound on off-shell pair slacks.

**Laplace split.** To separate the algebraic $r^{-6}$ long-range tail from the singular $r^{-12}$ core, split the Laplace integral at $\alpha = 1$ (`LJMod36AtomicCert.lj_laplace_split`):
$$V_{\mathrm{LJ}}(\ell |x|) = V_{\mathrm{long}}(s) + V_{\mathrm{short}}(s), \qquad s = b|x|^2,$$
where $V_{\mathrm{long}}(s) = \int_0^1 \tilde{w}(\alpha)\,e^{-\pi\alpha s/b}\,\mathrm{d}\alpha$ has radial Fourier transform $W_{\mathrm{short}}(s) = \int_1^\infty \tilde{w}(\alpha^{-1})\,\alpha^{-1} e^{-\pi\alpha s/b}\,\mathrm{d}\alpha$—smooth on $(0, \infty)$ with continuous extension to $s = 0$ (since $W_{\mathrm{short}}''(s) \to -\infty$ as $s \downarrow 0$; `LJ2DAnalyticBridgeAndUniqueness.laplace_split_cosine_inversion`, `LJMod36Operators.W_short_continuous`)—while $V_{\mathrm{short}}(s) = \int_1^\infty \tilde{w}(\alpha)\,e^{-\pi\alpha s/b}\,\mathrm{d}\alpha$ decays exponentially in $s$. Setting $f_{\mathrm{LJ}}(s) = V_{\mathrm{long}}(s) + F_1(s)$ and $\widehat{f_{\mathrm{LJ}}}(s) = W_{\mathrm{short}}(s) + F_2(s)$ with $\widehat{F_1} = F_2$, the nonnegativity conditions reduce to two divided slacks at damping $h = 17/50$:
$$J_R(s) := e^{\pi h s}\bigl(V_{\mathrm{short}}(s) - F_1(s)\bigr) \ge 0 \quad (s > 0), \qquad J_H(s) := e^{\pi h s}\bigl(W_{\mathrm{short}}(s) + F_2(s)\bigr) \ge 0 \quad (s \ge 0),$$
matched to second order (Hermite contact) at every admissible triangular-lattice shell $n \in \mathcal{N} := \{n \ge 1 : n \bmod 36 \in I\}$, where $I = \{0,1,3,4,7,9,12,13,16,19,21,25,27,28,31\}$ has $|I| = 15$ residues per 36-period.

**Modulo-36 folded atomic ansatz.** Using the periodic sine barrier $\Pi(s) = \prod_{a \in I} (2\sin\frac{\pi}{36}(s-a))^2$, two damping rates $H = 27/50$ and $h = 17/50$ (gap $\eta = H - h = 1/5$), ten finite collocation nodes $\mathsf{f} = \{1,3,4,7,9,12,13,16,19,21\}$, and infinite tail nodes $\mathcal{T} = \mathcal{N} \setminus \mathsf{f}$ (starting at $25$), the folded pair $\mathcal{F}_1 = U_1 + \widehat{U}_2$, $\mathcal{F}_2 = U_2 + \widehat{U}_1$ combines:
- periodic finite cardinal atoms with damping $H$ (20 finite Hermite parameters per side at $\mathsf{f}$, plus one fixed origin atom $c_{j,0}$);
- the leading barrier profile $e^{-\pi h s} C_j \Pi(s)$; and
- non-periodic cardinal tail columns $e^{-\pi h s} U_j^{\mathrm{t}}(s)$ parametrized by $w_j \in \ell^1(\mathcal{T}; \mathbb{R}^2)$ with continuous frequency support $[-5/6, 5/6]$.

The only chosen parameters are the three exact six-decimal rationals at the origin (`LJMod36Operators.lean`):
$$c_{1,0} = c_{2,0} = \frac{12471189}{10^6}, \qquad C_1 = -\frac{116604}{10^6}, \qquad C_2 = +\frac{116604}{10^6}, \qquad C_{\mathrm{abs}} = \frac{116604}{10^6}.$$

### 4.2 Pillar 2 — 160-bit pure-kernel interval engine, Ewald constants, and the Schur–Neumann fixed point

**160-bit integer dyadic interval engine ([`Lean/LJKernelIV.lean`](../Lean/LJKernelIV.lean)).** Real numbers are enclosed in dyadic integer intervals $\mathrm{RI} = \langle\mathrm{lo}, \mathrm{hi}\rangle$ scaled by $2^{160}$, with kernel-verified arithmetic, elementary functions, matrix-inverse enclosures, and the scaled exponential integral $F_n(x) = e^x E_n(x)$: for $x \ge 100$, $F_n(x)$ is bounded by its order-$K=94$ truncated asymptotic expansion (error $\le 778 \times 10^{-39}$ at $n=6$), while $0 < x < 100$ reduces to $x \ge 100$ via iterated exact binary doubling recurrences (`scaledExpIntBox`).

**Ewald splitting and certified lattice constants ([`Lean/LJA2ThetaPoisson.lean`](../Lean/LJA2ThetaPoisson.lean), [`Lean/LJEwaldConstants.lean`](../Lean/LJEwaldConstants.lean)).** Jacobi theta Poisson summation for $A_2$ is proved inside Lean, enabling Ewald evaluation of $Z_{A_2}(6)$, $Z_{A_2}(12)$, $a^*$, $\ell^2$, $e_{\mathrm{tri}}$, $C_{\mathrm{pos}}$, and $C_{\mathrm{neg}}$ in $2^{-160}$ intervals with certified widths below $1.5 \times 10^{-39}$, directly proving `LJEwaldConstants.a_star_ge_98_100` ($a^* \ge 98/100$).

**$21\text{D} + \ell^1$ Schur–Neumann contraction ([`Lean/LJMod36Spectral.lean`](../Lean/LJMod36Spectral.lean), [`Lean/LJMod36Operators.lean`](../Lean/LJMod36Operators.lean), [`Lean/LJOperatorWitnessData.lean`](../Lean/LJOperatorWitnessData.lean), [`Lean/LJOperatorNumericCert.lean`](../Lean/LJOperatorNumericCert.lean)).** Unifying the 20 finite-node coordinates and the origin atom into a 21-dimensional finite block coupled to $\ell^1(\mathcal{T}; \mathbb{R}^2)$, the linear collocation equations diagonalize into sum and difference modes $u_\pm = u_1 \pm u_2$, $w_\pm = w_1 \pm w_2$ governed by $(I \mp R)^{-1}$ and Schur complements $K_\pm$ (`LJMod36Operators.schur_solution`). Using the 224 public witness definitions in `LJOperatorWitnessData.lean`, `LJOperatorNumericCert.operatorCertHypotheses` certifies inside the kernel (via `decide +kernel`) all operator norms, matrix inverses ($\|(I-R)^{-1}\| \le 404/25$, $\|(I+R)^{-1}\| \le 389/100$), strict contractions ($\rho_+ < 14/10^7$, $\rho_- < 4/10^7$), and a posteriori error bounds:
$$\|w_i\|_1 \le a_{\mathrm{tail}} < \frac{38}{10^9}, \qquad \|u_i - a_i\|_1 \le \delta_{\mathrm{af}} < \frac{96}{10^6}.$$
These two bounds control the second derivative of the infinite-tail residual $\Delta J = J - \widetilde{J}$ against the truncated finite reference $\widetilde{J}$ via an explicit certified curvature envelope $\tau(s) = \mathrm{tail\_curv\_err}(s)$.

### 4.3 Pillar 3 — Exact $L^1$ Poisson summation and zero-gap equilibrium

The finite ansatz does not impose $\widehat{f_{\mathrm{LJ}}}(0) = 0$ directly. Instead, absolute $L^1$ summability on both sides (algebraic $O(|u|^{-6})$ on the primal lattice and Gaussian $O(e^{-\pi h b |\xi|^2})$ on the dual lattice) justifies $L^1$ Poisson summation, while uniform derivative bounds on a neighborhood of $l = 1$ (specifically $l \in (1/2, 2)$) controlled by a summable dominating series ($O(q(m,n)^{-3})$, via `hasDerivAt_tsum_of_isPreconnected` in `LJMod36PoissonDeriv.lean`) justify termwise parametric differentiation with respect to lattice dilation $l > 0$ (`LJMod36RawPoissonBridge.lj_raw_scaled_poisson`):
$$f_{\mathrm{LJ}}(0) + 2\,E_{\mathrm{lat}}(l) = l^{-2}\widehat{f_{\mathrm{LJ}}}(0) + R_{\mathrm{dual}}(l).$$
Because the dual Hermite matching creates double zeros of $\widehat{f_{\mathrm{LJ}}}$ at every nonzero shell of $\Lambda^*$, both $R_{\mathrm{dual}}(1) = 0$ and $R_{\mathrm{dual}}'(1) = 0$ (`hasDerivAt_R_dual_raw_at_one`). On the primal side, Hermite matching transmits the lattice energy derivative $E_{\mathrm{lat}}'(1) = a^* e'(a^*) = 0$ (`hasDerivAt_E_lat_raw_at_one`). Differentiating the Poisson identity at $l=1$ immediately forces $\widehat{f_{\mathrm{LJ}}}(0) = 0$, and evaluating at $l=1$ then yields $-\tfrac12 f_{\mathrm{LJ}}(0) = E_{\mathrm{lat}}(1) = e_{\mathrm{tri}}$ (`LJMod36RawPoissonBridge.lj_raw_zero_gap_equilibrium`).

### 4.4 Pillar 4 — Pure-kernel sign certification across $(0, \infty)$

For every $s > 0$, nonnegativity and strict off-shell positivity of the slacks $J_R, J_H$ are proved purely inside the Lean 4.36.0 kernel across three overlapping closed regimes covering $(0, \infty)$:

1. **Origin regime $(0, 1/25]$ ([`Lean/LJBoxCerts/Shard0.lean`](../Lean/LJBoxCerts/Shard0.lean)):**
   - Primal slack: `shard0_origin_primal` certifies $\widetilde{J}_R(s) > \mathrm{tail\_curv\_err}(0)$ on $(0, 1/25]$, giving $J_R(s) > 0$ via `LJPeriodicUniquenessBridge.origin_primal_strict_pos` (anchored at $m=1$).
   - Dual slack: `shard0_origin_dual_slope` certifies the finite-reference slope lower bound $\widetilde{J}_H'(s) \ge 44$ over **40 subintervals** (41 rational grid points `originPoints`) on $(0, 1/25)$. Since $J_H(0) = 0$ (Pillar 3), $\Delta J_H'(1) = 0$, and $44 > 2M_0$ (with $2M_0 \le 0.28331$ externally, safety factor $> 155$), `LJPeriodicUniquenessBridge.origin_slope_transfer_nonneg_right` transfers this to $J_H(s) \ge 0$ on $[0, 1/25]$.

2. **Finite half-cell regime $[1/25, 29/2] = [0.04, 14.5]$ ([`Lean/LJBoxCerts/Common.lean`](../Lean/LJBoxCerts/Common.lean), [`CollapsedData.lean`](../Lean/LJBoxCerts/CollapsedData.lean), [`Shard1.lean`](../Lean/LJBoxCerts/Shard1.lean)–[`Shard6.lean`](../Lean/LJBoxCerts/Shard6.lean)):**
   - Partitioned into 14 half-cells anchored at the finite nodes $m \in \{1,3,4,7,9,12,13\}$: $[0.04,1]$, $[1,2]$, $[2,3]$, $[3,3.5]$, $[3.5,4]$, $[4,5.5]$, $[5.5,7]$, $[7,8]$, $[8,9]$, $[9,10.5]$, $[10.5,12]$, $[12,12.5]$, $[12.5,13]$, $[13,14.5]$.
   - Certified by **257 pure-kernel $160$-bit dyadic boxes** split across six shards—`Shard1` (37 boxes on $[1/25, 2]$), `Shard2` (36 on $[2, 4]$), `Shard3` (52 on $[4, 7]$), `Shard4` (36 on $[7, 9]$), `Shard5` (52 on $[9, 12]$), and `Shard6` (44 on $[12, 29/2]$)—each discharged by `decide +kernel`. On each box, the deleted-jet transfer lemma (`LJPeriodicUniquenessBridge.deleted_jet_strict_pos`) converts $\tau(\min(m,s))(s-m)^2 < \widetilde{J}(s)$ into strict off-shell positivity $J_R(s) > 0$ and $J_H(s) > 0$.

3. **Unbounded tails $[14.5, \infty)$ ([`Lean/LJSineBarrier.lean`](../Lean/LJSineBarrier.lean)):**
   - On each of the 15 cells of one 36-period starting at $29/2$ (`cell : Fin 15 → ℕ × ℕ × ℕ`, indexed by `i : Fin 15`), `LJSineBarrier.product_split` factors the periodic sine barrier as
     $$\Pi(s) = \mathrm{arc}(s - \mathrm{anchor}_i)^2 \cdot \mathrm{rest}_i(s)^2, \qquad \mathrm{arc}(t) := 2\sin\left(\frac{\pi}{36} t\right),$$
     separating the anchor factor from the product $\mathrm{rest}_i(s)$ of the **14 remaining positive-arc factors**.
   - For the anchor factor, `slope_le` proves a uniform cubic-sine lower bound $\mathrm{slope}_i \cdot |y| \le |\mathrm{arc}(y)|$ for $|y| \le \mathrm{radius}_i \le 3$.
   - For the 14 remaining factors, `log_arc_concave` and `log_rest_concave` prove that $\log \circ \mathrm{rest}_i$ is concave on each cell, so `sine_sq_factor_log_concave` reduces $\min_{s \in [\mathrm{lo}_i, \mathrm{hi}_i]} \mathrm{rest}_i(s)$ to its two endpoints, which are lower-bounded by the 4-term alternating sine polynomial `sin_seventh` and checked in rational arithmetic by `endpoints` (`decide +kernel`).
   - Combining both factors in `cell_lower` certifies the exact rational barriers
     $$\Pi(s) \ge 3\,(s-m)^2 \quad\text{on }[14.5, 23)\quad (\text{\texttt{sineProduct\_middle\_lower}}), \qquad \Pi(s) \ge \frac{54}{1000}(s-m)^2 \quad\text{on }[23, \infty)\quad (\text{\texttt{sineProduct\_far\_lower}}),$$
     with strict inequality for $s \ne m$. Pairing these with `LJPeriodicUniquenessBridge.strict_tail_margins` and `unbounded_tail_strict_pos` proves $J_R(s) > 0$ and $J_H(s) > 0$ off $\mathcal{N}$ on all of $[14.5, \infty)$.

Assembling all three regimes yields `FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate`, from which the Bochner inequality and finite-cluster energy convergence give `FinalUnconditionalTheorem.lj2d_unconditional_exact_crystallization`.

### 4.5 Pillar 5 — Unconditional strict periodic global uniqueness

Given any periodic configuration $\mathcal{P} \subset \mathbb{R}^2$ (`PeriodicConfiguration M`, rank-2 period lattice, $M \ge 1$ motif points) with energy per particle $e_{\mathrm{tri}}$:

1. **Arbitrary-basis inset-box convergence** ([`Lean/LJPeriodicUniquenessBridge.lean`](../Lean/LJPeriodicUniquenessBridge.lean)): restricting $\mathcal{P}$ to growing fundamental-domain boxes $B_L$ gives finite configurations whose energy per particle converges to the periodic energy $e_{\mathrm{tri}}$ while keeping every inter-site pair difference appearing with linear multiplicity in $L^2$.
2. **Off-shell elimination:** If any two distinct sites $x, y \in \mathcal{P}$ had $|x - y|^2 \notin \{m(a^*)^2 : m \in \mathcal{N}\}$, strict off-shell positivity of the primal slack $V_{\mathrm{LJ}}(|x-y|) - f_{\mathrm{LJ}}(\ell^{-1}(x-y)) > 0$ would force a uniform positive energy excess per particle on all large boxes $B_L$, contradicting $E(\mathcal{P}) = e_{\mathrm{tri}}$.
3. **Equilateral rigidity without spacing assumptions:** Hence every distinct pair distance in $\mathcal{P}$ belongs to $\{a^*\sqrt{m} : m \in \mathcal{N}\}$. Using the kernel-certified bound $a^* \ge 98/100$ (`a_star_ge_98_100`), a site with no equilateral triangle of side $a^*$ has at most 3 neighbors at exact distance $a^*$ (`four_neighbors_force_equilateral_triangle`, `no_equilateral_local_energy_lower_bound`) and strictly higher local energy than $2 e_{\mathrm{tri}}$, so an exact equilateral triangle of side $a^*$ must exist; the rigidity theorem in [`Lean/LJ2DAnalyticBridgeAndUniqueness.lean`](../Lean/LJ2DAnalyticBridgeAndUniqueness.lean) then forces every site onto the generated triangular lattice $T(a^* A_2)$, and strict negativity $V_{\mathrm{LJ}}(|p|) < 0$ for all $p \in a^* A_2 \setminus \{0\}$ rules out vacancies.

This yields `FinalUnconditionalTheorem.lj2d_unconditional_periodic_global_uniqueness` with zero extra hypotheses.

### 4.6 Pillar 6 — Quantitative finite-$N$ structural crystallization and empirical Palm weak convergence

Let $(X_N)_{N \ge 1}$ be **any** sequence of injective $N$-point configurations with $\eta_N := E_{\mathrm{LJ}}(X_N)/N - e_{\mathrm{tri}} \to 0$.

**Step 1: Continuous off-shell excess floor and pair concentration ([`Lean/LJFiniteExcessAndPacking.lean`](../Lean/LJFiniteExcessAndPacking.lean)).** Fix any $R_0 > 0$ and $\delta > 0$, and define the ordered off-shell pair set
$$\mathcal{B}(X; R_0, \delta) := \bigl\{(i,j) \in \{1,\dots,N\}^2 : i \ne j,\ |x_i - x_j| \le R_0,\ \forall m \in \mathcal{N},\ \bigl||x_i - x_j| - a^*\sqrt{m}\bigr| \ge \delta\bigr\}.$$
The radial primal excess $E_{\mathrm{rad}}(r) := V_{\mathrm{LJ}}(r) - f_{\mathrm{LJ}}(\ell^{-1} (r,0))$ is continuous on $(0, \infty)$, diverges as $r \to 0^+$ (giving $t > 0$ with $E_{\mathrm{rad}}(r) \ge 1$ for all $r \in (0, t)$), and is strictly positive off $\{a^*\sqrt{m} : m \in \mathcal{N}\}$. Setting $r_{\min} := \min(t, R_0/2) > 0$ and the compact off-shell set $K := [r_{\min}, R_0] \cap \{r \in \mathbb{R} : \forall m \in \mathcal{N},\ |r - a^*\sqrt{m}| \ge \delta\}$, we obtain a positive floor $c = c(R_0, \delta) > 0$ (`exists_off_shell_excess_floor`) by setting $c := \min(1, \min_K E_{\mathrm{rad}})$ when $K$ is nonempty and $c := 1$ when $K$ is empty. Dropping the nonnegative Fourier integral in the Bochner excess identity immediately gives, for every injective $N$-point configuration $X$ ($N \ge 1$) and hence along $(X_N)$ (`lj2d_unconditional_pair_excess_concentration`, `lj2d_unconditional_pair_excess_tendsto_zero`):
$$\#\mathcal{B}(X; R_0, \delta) \le \frac{2N}{c}\left(\frac{E_{\mathrm{LJ}}(X)}{N} - e_{\mathrm{tri}}\right), \qquad \#\mathcal{B}(X_N; R_0, \delta) = O_{R_0,\delta}(N\eta_N) = o(N).$$
For any $R_0 \ge a^*$, every pair closer than $a^* - \delta$ lies in $\mathcal{B}(X; R_0, \delta)$, enforcing hard-core exclusion $|x_i - x_j| \ge a^* - \delta$ outside at most $o(N)$ exceptional particles.

**Step 2: Two-stage geometric cleaning, uniform packing, and exact energy splitting ([`Lean/LJFiniteExcessAndPacking.lean`](../Lean/LJFiniteExcessAndPacking.lean)).** Fix $R_1 \ge 2a^*$ and $0 < \delta \le \min(a^*/100, 1/100)$. Define bad endpoints $B_1 = \{i : \exists j,\ (i,j) \in \mathcal{B}(X; 2R_1, \delta)\}$, clean-1 sites $C = B_1^c$, and clean-2 sites $G = \{i \in C : \forall j \in B_1,\ |x_i - x_j| > R_1\}$. Every $i \in C$ is $(a^* - \delta)$-separated (hence $97/100$-separated) from *all* other particles, giving a $\delta$-independent disk-packing bound $\#(C \cap \overline{B}_r(x)) \le K_{\mathrm{pack}}(r) = \lceil(4r/a^* + 1)^2\rceil$, $|G^c| \le (1 + K_{\mathrm{pack}}(R_1))|B_1| = o(N)$, dyadic annulus bounds on cross-interactions ($\sum_{i \in C} V_{\mathrm{LJ}}(|x_i - x_j|) \ge -C_{\mathrm{pack}}$) and far-field tails ($\sum_{j \in C, |x_j - x_i| > R_1} |V_{\mathrm{LJ}}(|x_i - x_j|)| \le C_{\mathrm{far}} R_1^{-4}$), and—applying the universal lower bound $E_{\mathrm{LJ}}(X|_{B_1}) \ge |B_1| e_{\mathrm{tri}}$ to cancel $|B_1| e_{\mathrm{tri}}$ identically—the clean-1 average excess bound:
$$\frac{1}{N}\sum_{i \in C}\bigl(e_i^{(C)} - 2e_{\mathrm{tri}}\bigr) \le 2\left(\frac{E_{\mathrm{LJ}}(X)}{N} - e_{\mathrm{tri}}\right) + 2C_{\mathrm{pack}}\frac{|B_1|}{N} \to 0.$$

**Step 3: Energetic dichotomy, compactness snapping, and fixed-event Markov split ([`Lean/LJLocalRigidityAndVacancy.lean`](../Lean/LJLocalRigidityAndVacancy.lean)).** Each clean-1 site $i \in C$ falls into one of two cases based on its shifted local patch $S_i = \{x_j - x_i : j \in C,\ |x_j - x_i| \le R_1\}$:
- **Case A (no $\delta$-near-equilateral triangle at $0$):** Since $2 \notin I$, any four near-neighbors at distance $a^* \pm \delta$ would be pairwise $\ge (\sqrt{3}a^* - \delta)$ apart, violating $0 \le |\sum_{k=1}^4 u_k|^2 = 4\sum |u_k|^2 - \sum_{k<l} |u_k - u_l|^2$ (`four_near_neighbors_contradiction`). Hence at most 3 near-neighbors exist, and the remaining separated tail forces an $O(1)$ penalty $e_i^{(C)} \ge 2e_{\mathrm{tri}} + 1/5$ (`case_a_energy_lower`).
- **Case B (a $\delta$-near-equilateral triangle exists):** By compactness of $(\overline{B}_{R_1}(0))^k$ over $k \le K_{\mathrm{pack}}(R_1)$ and equilateral rigidity (`near_equilateral_compactness_snap`), for any target accuracy $\eta > 0$ there is $\delta(R_1, \eta) > 0$ such that $S_i$ snaps within $\eta$ to an injective subset of $Q(a^* A_2)$ for some $Q \in O(2)$. Because $a^* \ge 98/100 > 2^{-1/6}$, every nonzero lattice site satisfies $V_{\mathrm{LJ}}(|p|) < 0$ (`a2Pt_potential_neg`), yielding a strict vacancy floor $\mu(R) = \min(\{1\} \cup \{|V_{\mathrm{LJ}}(|p|)| : p \in \mathcal{L}_R \setminus \{0\}\}) > 0$ (`vacancyFloor_pos`). Lipschitz transfer on $[97/100, \infty)$ gives a uniform lower bound $e_i^{(C)} - 2e_{\mathrm{tri}} \ge -C_{\mathrm{far}} R_1^{-4} - K_{\mathrm{pack}}(R_1) L_V \eta$, plus $+\mu(R)$ whenever any nonzero site of $\mathcal{L}_R$ is missing.

Choosing parameters in strict acyclic order ($R_1 \to \eta \to \delta$) for a fixed geometric event $\mathcal{G}_N$ and splitting the clean-1 average over $D = G \cap \mathcal{G}_N^c$ and $C \setminus D$ proves $|\mathcal{G}_N|/N \to 1$—both for exact non-shell balls (`lj2d_unconditional_local_crystallization_nonshell`) and for arbitrary-radius $\varepsilon$-collar balls (`lj2d_unconditional_local_crystallization_collar`). Because $Q_i \in O(2)$ may vary with $i$, macroscopic polycrystalline grains and $o(N)$ boundary/grain-boundary defects are permitted.

**Step 4: Empirical Palm weak convergence ([`Lean/LJEmpiricalPalmConvergence.lean`](../Lean/LJEmpiricalPalmConvergence.lean)).** Given $\varphi = (\varphi_1, \dots, \varphi_m) \in C_c(\mathbb{R}^2)^m$ supported inside $B_{R-1}(0)$ and bounded continuous $F : \mathbb{R}^m \to \mathbb{R}$ ($|F| \le M_F$), define $\Sigma_{X,i}(\varphi; U) = (\sum_j \varphi_k(U(x_j - x_i)))_{k=1}^m$ and $\Sigma_{A_2}(\varphi; Q) = (\sum_{p \in a^* A_2} \varphi_k(Qp))_{k=1}^m$. For any tolerance $\eta > 0$, uniform continuity of $\varphi$ and $F$ on compact balls yields a sufficiently small $\varepsilon = \varepsilon(\varphi, F, \eta) \in (0, a^*/4)$ (`collar_observable_control`) such that at every collar-matched site $i \in \mathcal{G}_N^{\mathrm{col}}(R, \varepsilon)$ with local isometry $Q_i \in O(2)$,
$$\bigl|F\bigl(\Sigma_{X_N,i}(\varphi; U)\bigr) - F\bigl(\Sigma_{A_2}(\varphi; U Q_i)\bigr)\bigr| < \eta \qquad \forall U \in O(2).$$
- If $F(\Sigma_{A_2}(\varphi; Q)) = F(\Sigma_{A_2}(\varphi; I))$ for all $Q \in O(2)$, taking $U = I$ yields direct convergence (`lj2d_unconditional_palm_o2_invariant`).
- Without any invariance assumption on $F$, decomposing every $Q_i \in O(2)$ as $R_\alpha$ or $R_\alpha \circ J$ (`linearIsometryEquiv_point2_eq_rot_or_refl`) and using horizontal-reflection invariance of $a^* A_2$ via $(m,n) \mapsto (m+n,-n)$ (`reflX_a2Vec`, `latticeSum_reflX`) shows that the $SO(2)$-average $\frac{1}{2\pi}\int_0^{2\pi} F(\Sigma_{A_2}(\varphi; R_\theta Q_i))\,\mathrm{d}\theta$ is independent of $Q_i \in O(2)$ (`lattice_palm_integral_eq_of_isometry`), simultaneously proving both `lj2d_unconditional_palm_so2_averaged` and the exact $SO(2) = O(2)$ identity `lj2d_lattice_palm_so2_eq_o2`.

### 4.7 Pillar 7 — Exact closed-form one-dimensional companion theorem ($-715/691$)

In one dimension ([`Lean/LJ1DExactZeroGap.lean`](../Lean/LJ1DExactZeroGap.lean)), the Fourier minorant collapses completely into closed rational form with **zero interval arithmetic**. At the equilibrium lattice spacing $a_1^* = (\zeta(12)/\zeta(6))^{1/6}$ where $e_{\mathrm{tri}}^{(1)} = -\zeta(6)^2/\zeta(12) = -715/691$ (`eZ_exact_eq_zeta`), Poisson summation converts Hermite interpolation at $\mathbb{Z} \setminus \{0\}$ into a degree-13 Bernoulli polynomial identity (`fHat1DPoly_eq_bernoulli`) that simplifies via $B_6 = 1/42$ and $B_{12} = -691/2730$ to (`fHat1DPoly_factored`, `fHat1D`, `fHat1D_even`):
$$\widehat{F}_1(k) = |k|^2(1-|k|)^3 Q_8(|k|) \quad (|k| \le 1), \qquad \widehat{F}_1(k) = 0 \quad (|k| \ge 1),$$
extended evenly to $(-1, 0)$ via $\widehat{F}_1(-k) = \widehat{F}_1(k)$, where $Q_8(k)$ has strictly positive Bernstein coefficients on $[0,1]$ (`Q8_pos_on_unit_interval`), so $\widehat{F}_1 \ge 0$ everywhere. Term-by-term integration gives $\int_0^1 \widehat{F}_1(k)\,\mathrm{d}k = 715/691$ (`fHat1DPoly_half_integral`), hence $-\tfrac12 F_1(0) = -715/691$ (`F1D_zero`). Integrating $2\int_0^1 \widehat{F}_1(k)\cos(2\pi x k)\,\mathrm{d}k$ by parts 13 times yields the exact slack factorization (`F1D_gap_exact`):
$$V_1(a_1^* |x|) - F_1(x) = \sin^2(\pi x)\,\mathrm{gapFactor}\bigl((2\pi x)^{-1}\bigr) > 0 \qquad (x \in \mathbb{R} \setminus \mathbb{Z}),$$
where $\mathrm{gapFactor}(u) = u^4 \cdot \frac{2882880}{477481}(142 + 8105 u^2 + 346080 u^4 + 10810800 u^6 + 216216000 u^8 + 2594592000 u^{10})$ has all positive coefficients. Rescaled 1D Bochner (`bochner_1d_lj_lower_bound_rescaled`) yields the unconditional bound `lj1d_exact_lower_bound`, and Cesàro summation of the lattice chain gives `latticeChain_energy_per_particle_tendsto`.

---

## 5. Verified Theorem Index

### 5.1 The 10 zero-extra-hypothesis flagship 2D theorems

All 10 declarations below pass exact zero-extra-hypothesis signature verification in [`Lean/verify_all.sh`](../Lean/verify_all.sh) and depend solely on `{propext, Classical.choice, Quot.sound}`:

| # | Fully Qualified Lean Name | Statement | Source |
|---:|---|---|---|
| 1 | `FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate` | Existence of radial minorant $f_{\mathrm{LJ}}$ with $\widehat{f_{\mathrm{LJ}}} \in L^1$, $\widehat{f_{\mathrm{LJ}}} \ge 0$, cosine inversion, strict off-shell minorization, and $-\tfrac12 f_{\mathrm{LJ}}(0) = e_{\mathrm{tri}}$ | [`FinalUnconditionalTheorem.lean`](../Lean/FinalUnconditionalTheorem.lean) |
| 2 | `FinalUnconditionalTheorem.lj2d_unconditional_exact_crystallization` | $E_{\mathrm{LJ}}(X)/N \ge e_{\mathrm{tri}}$ for all $N \ge 1$ and injective $X$, plus $\lim_{N\to\infty} E_{\mathrm{LJ}}^*(N)/N = e_{\mathrm{tri}}$ | [`FinalUnconditionalTheorem.lean`](../Lean/FinalUnconditionalTheorem.lean) |
| 3 | `FinalUnconditionalTheorem.lj2d_unconditional_periodic_global_uniqueness` | Every periodic configuration with energy $e_{\mathrm{tri}}$ is a Euclidean image $T(a^* A_2)$ (no pair-distance/spacing assumptions) | [`FinalUnconditionalTheorem.lean`](../Lean/FinalUnconditionalTheorem.lean) |
| 4 | `FinalStage4CrystallizationTheorem.lj2d_unconditional_pair_excess_concentration` | Quantitative off-shell pair count $\#\mathcal{B}(X;R_0,\delta) \le \frac{2N}{c}(E_{\mathrm{LJ}}(X)/N - e_{\mathrm{tri}})$ | [`FinalStage4CrystallizationTheorem.lean`](../Lean/FinalStage4CrystallizationTheorem.lean) |
| 5 | `FinalStage4CrystallizationTheorem.lj2d_unconditional_pair_excess_tendsto_zero` | $\#\mathcal{B}(X_N;R_0,\delta)/N \to 0$ along every asymptotically optimal sequence | [`FinalStage4CrystallizationTheorem.lean`](../Lean/FinalStage4CrystallizationTheorem.lean) |
| 6 | `FinalStage4CrystallizationTheorem.lj2d_unconditional_local_crystallization_nonshell` | $(1 - o(1))$ fraction of sites have exact $\varepsilon$-close site-by-site bijections to $Q_i(\mathcal{L}_R)$ at every non-shell radius $R$ | [`FinalStage4CrystallizationTheorem.lean`](../Lean/FinalStage4CrystallizationTheorem.lean) |
| 7 | `FinalStage4CrystallizationTheorem.lj2d_unconditional_local_crystallization_collar` | $(1 - o(1))$ fraction of sites have exact $\varepsilon$-collar bijections to $Q_i(\mathcal{L}_R)$ at every $R > 0$ and $0 < \varepsilon < a^*/4$ | [`FinalStage4CrystallizationTheorem.lean`](../Lean/FinalStage4CrystallizationTheorem.lean) |
| 8 | `FinalStage4CrystallizationTheorem.lj2d_unconditional_palm_o2_invariant` | Direct convergence of empirical Palm averages for $O(2)$-orbit-invariant bounded continuous cylinder observables | [`FinalStage4CrystallizationTheorem.lean`](../Lean/FinalStage4CrystallizationTheorem.lean) |
| 9 | `FinalStage4CrystallizationTheorem.lj2d_unconditional_palm_so2_averaged` | Convergence of $SO(2)$-averaged empirical Palm functionals for general bounded continuous cylinder observables | [`FinalStage4CrystallizationTheorem.lean`](../Lean/FinalStage4CrystallizationTheorem.lean) |
| 10 | `FinalStage4CrystallizationTheorem.lj2d_lattice_palm_so2_eq_o2` | Equality of the triangular lattice's $SO(2)$-average and full $O(2)$-average via horizontal reflection symmetry | [`FinalStage4CrystallizationTheorem.lean`](../Lean/FinalStage4CrystallizationTheorem.lean) |

### 5.2 Key companion 1D and pure-kernel certificate declarations

- **1D exact zero-gap companion** ([`Lean/LJ1DExactZeroGap.lean`](../Lean/LJ1DExactZeroGap.lean), 57 public theorems): `LJ1DExactZeroGap.lj1d_exact_lower_bound`, `LJ1DExactZeroGap.latticeChain_energy_per_particle_tendsto`, `LJ1DExactZeroGap.F1D_gap_exact`, `LJ1DExactZeroGap.F1D_strict_minorant_off_lattice`, `LJ1DExactZeroGap.F1D_asymptotic_fourth_order`.
- **Kernel interval engine and constants**: `LJEwaldConstants.a_star_ge_98_100` ([`Lean/LJEwaldConstants.lean`](../Lean/LJEwaldConstants.lean)), `LJMod36Operators.schur_solution` ([`Lean/LJMod36Operators.lean`](../Lean/LJMod36Operators.lean)), `LJOperatorNumericCert.operatorCertHypotheses` ([`Lean/LJOperatorNumericCert.lean`](../Lean/LJOperatorNumericCert.lean)), `LJMod36RawPoissonBridge.lj_raw_zero_gap_equilibrium` ([`Lean/LJMod36RawPoissonBridge.lean`](../Lean/LJMod36RawPoissonBridge.lean)).
- **Kernel sign certificates**: `LJBoxCerts.shard0_origin_primal` and `LJBoxCerts.shard0_origin_dual_slope` ([`Lean/LJBoxCerts/Shard0.lean`](../Lean/LJBoxCerts/Shard0.lean)); `LJBoxCerts.shard1_half_cells`–`shard6_half_cells` ([`Shard1.lean`](../Lean/LJBoxCerts/Shard1.lean)–[`Shard6.lean`](../Lean/LJBoxCerts/Shard6.lean), 257 boxes total); `LJSineBarrier.sineProduct_middle_lower` and `LJSineBarrier.sineProduct_far_lower` ([`Lean/LJSineBarrier.lean`](../Lean/LJSineBarrier.lean)); `LJPeriodicUniquenessBridge.origin_slope_transfer_nonneg_right` and `LJPeriodicUniquenessBridge.strict_tail_margins` ([`Lean/LJPeriodicUniquenessBridge.lean`](../Lean/LJPeriodicUniquenessBridge.lean)).

### 5.3 Complete 33-module inventory

Enumerated directly from the compiled Lean 4.36.0 environment (`.thmInfo` and public witness `.defnInfo`) as logged in [`Lean/verify_all_axioms.log`](../Lean/verify_all_axioms.log):

| Subsystem | Modules | Public Theorems | Lines | Module Breakdown |
|---|---:|---:|---:|---|
| Foundations, Bochner kernel, 1D exact theorem & analytic bridge | 5 | 209 | 3,290 | `LJBochnerKernel` (23), `LJMod36AtomicCert` (58), `LJ1DExactZeroGap` (57), `LJ2DExplicitCertSoundness` (33), `LJ2DAnalyticBridgeAndUniqueness` (38) |
| 160-bit kernel interval engine, Ewald splitting & constants | 5 | 290 | 4,459 | `LJKernelIV` (168), `LJA2ThetaPoisson` (59), `LJEwaldData` (16), `LJEwaldSpectral` (12), `LJEwaldConstants` (35) |
| Modulo-36 spectrum, 21D+tail contraction & $L^1$ Poisson bridge | 6 | 727 | 11,884 | `LJMod36Spectral` (233), `LJMod36Operators` (325), `LJMod36PoissonDeriv` (37), `LJMod36RawPoissonBridge` (10), `LJOperatorWitnessData` (224 public data defs), `LJOperatorNumericCert` (122) |
| Kernel box certificates, sine barriers & bulk/periodic assembly | 12 | 150 | 5,034 | `LJBoxCerts.Common` (112), `CollapsedData` (2), `Shard0` (2), `Shard1`–`Shard6` (1 each; 257 boxes), `LJSineBarrier` (8), `LJPeriodicUniquenessBridge` (17), `FinalUnconditionalTheorem` (3) |
| Finite-$N$ statistical, local configuration & empirical Palm crystallization | 5 | 112 | 2,061 | `LJStage4Defs` (33), `LJFiniteExcessAndPacking` (43), `LJLocalRigidityAndVacancy` (16), `LJEmpiricalPalmConvergence` (11), `FinalStage4CrystallizationTheorem` (9, including 2 re-exported aliases) |
| **Total (all PASS, standard 3 axioms only)** | **33** | **1,488** | **26,728** | + **224** public data definitions; `dep_skews = 0`; **10/10** exact flagship signatures PASS |

---

## 6. Reproducibility, External Cross-Checks, and Open Problems

### 6.1 Pure-kernel verification

The suite targets `leanprover/lean4:v4.36.0` ([`lean-toolchain`](../../../lean-toolchain)) with Mathlib via `lake`, and uses `tectonic` for PDF compilation, and `mpmath` for `scripts/19_phase1a_rigorous_iv_verifier.py` (`scripts/23_independent_dyadic_iv_crosscheck.py` uses the Python standard library only). From `Conjectures/LJCrystallization`:

```bash
# Clean rebuild of all 33 production modules, static hygiene scan,
# Lean-Environment .thmInfo enumeration, transitive axiom audit, and 10/10 signature check
bash Lean/verify_all.sh --rebuild

# Audit already-compiled .olean artifacts; when any .lean source is newer than its
# installed .olean, verify_all.sh automatically triggers a strict temporary-directory
# rebuild and verifies byte-for-byte .olean identity without overwriting installed artifacts
bash Lean/verify_all.sh
```

To compile the full manuscript [`paper/main.tex`](../paper/main.tex) locally into `paper/main.pdf` in a subshell (keeping the current working directory unchanged for subsequent `scripts/` commands):

```bash
(cd paper && tectonic main.tex)
```

### 6.2 Independent external interval cross-checks (outside the TCB)

Strictly outside the trusted computing base of the Lean 4.36.0 kernel proof, two external zero-oracle Python interval verifiers built on **independent interval-arithmetic engines** (sharing the Lean-source parsing/transcription helper and cross-comparing their exported outputs) re-certify all constants, operator norms, origin slope, 14 half-cell bounds, and tail ratios (archived outputs in [`results/19_phase1a_rigorous_iv_certificate.json`](../results/19_phase1a_rigorous_iv_certificate.json) and [`results/23_independent_dyadic_crosscheck.json`](../results/23_independent_dyadic_crosscheck.json)):

1. [`scripts/19_phase1a_rigorous_iv_verifier.py`](../scripts/19_phase1a_rigorous_iv_verifier.py): 55-digit (186-bit) strictly outward-rounded interval arithmetic (`mpmath` 1.3.0) using exact closed forms, Apéry series, Euler–Maclaurin bracketing, and Stieltjes continued fractions (1,122 half-cell boxes, 40 origin subintervals, wall time 162.66 s).
2. [`scripts/23_independent_dyadic_iv_crosscheck.py`](../scripts/23_independent_dyadic_iv_crosscheck.py): 200-bit pure-integer dyadic arithmetic with zero third-party libraries (249 own half-cell boxes, 275 boxes re-verifying all 14 published half-cell bounds, 40 origin boxes, 81/81 directed binary64 and 35-digit decimal endpoint checks, 118 structured checks against `LJMod36AtomicCert.lean`, wall time 10.58 s).

### 6.3 Open problems

1. **Three-dimensional untruncated $(12,6)$ Lennard–Jones crystallization:** resolving HCP ($-8.61107118$) vs. FCC ($-8.61020023$) stacking competition and higher-order multi-point relaxations.
2. **Global defect-free monocrystalline rigidity and sharp $O(\sqrt{N})$ Wulff perimeter asymptotics** for individual finite-$N$ global ground states of the 2D untruncated $(12,6)$ potential.
3. **Positive-temperature phase transitions and non-periodic shift-invariant zero-excess point processes** in 2D.
4. **Exact threshold of $(p,q)$ exponents** admitting an infinite-tail two-point certificate and fixed-density optimality in the compressed regime $\rho > \rho^*$.

### References

- M. J. Colbrook, *The bulk energy of the planar Lennard–Jones potential*, Department of Applied Mathematics and Theoretical Physics, University of Cambridge, Zenodo preprint [23835694](https://zenodo.org/records/23835694) (31 October 2026; public preprint, pending peer review and independent verification).
- OpenAI, *An atomic certificate for triangular-lattice universal optimality*, OpenAI Math Preprint #090 (26 September 2026), Lean 4 sources at [github.com/openai/math](https://github.com/openai/math).
- H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and M. Viazovska, *Universal optimality of the $E_8$ and Leech lattices and interpolation problems for radial Schrödinger operators*, Invent. Math. **228** (2022), 719–801.
- H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math. Soc. **20** (2007), 99–148.
- X. Blanc and M. Lewin, *The crystallization conjecture: a review*, EMS Surv. Math. Sci. **2** (2015), 255–306.
- F. Theil, *A proof of crystallization in two dimensions*, Comm. Math. Phys. **262** (2006), 209–236.
- C. S. Gardner and C. Radin, *The infinite-volume ground state of the Lennard-Jones potential*, J. Stat. Phys. **20** (1979), 719–724.
- L. Bétermin and P. Zhang, *Minimization of energy per particle among Bravais lattices in $\mathbb{R}^2$: Lennard-Jones and Thomas-Fermi cases*, Commun. Contemp. Math. **17** (2015), 1450049; L. Bétermin, *Optimality of the triangular lattice for Lennard-Jones type lattice energies: a computer-assisted method*, J. Phys. A **56** (2023), 145204.
- M. Friedrich, L. Kreutz, and U. Stefanelli, *Crystallization in the Winterbottom shape and sharp fluctuation laws*, arXiv:2509.05642 (2025).

### License & Attribution

Released under the [Apache-2.0](../../../LICENSE) license as part of `FormalChem`.
Contributors (GitHub archive): Keqin Hu. Human academic responsibility: Keqin Hu (Oasis Era, `hkq@lvzhou.tech`).
