# Two-Dimensional Untruncated Physical $(12,6)$ Lennard–Jones Crystallization

This directory contains a pure-kernel Lean 4 formalization suite and accompanying manuscript proving the free-density bulk energy lower bound, exact thermodynamic limit, unconditional strict periodic global uniqueness, and unconditional quantitative finite-$N$ local and empirical Palm crystallization for the two-dimensional untruncated physical $(12,6)$ Lennard–Jones potential $V_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6}$, together with an unconditional closed-form one-dimensional companion theorem ($-715/691$).

> **Verification Status (`Lean 4.36.0` / Mathlib):** **33 production Lean 4 modules** (**26,728 lines**), **1,488 non-internal Lean-Environment public theorems**, **224 public data definitions**, and **10/10 exact zero-extra-hypothesis top-level unconditional theorem signatures** ([`FinalUnconditionalTheorem.lean`](Lean/FinalUnconditionalTheorem.lean): 3; [`FinalStage4CrystallizationTheorem.lean`](Lean/FinalStage4CrystallizationTheorem.lean): 7), plus the closed-form 1D companion module [`LJ1DExactZeroGap.lean`](Lean/LJ1DExactZeroGap.lean). Every module compiles under `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` with **zero `ofReduceBool`**, **zero external numerical oracles in the trusted computing base**, `dep_skews = 0`, and **standard foundational axioms only** (`{propext, Classical.choice, Quot.sound}`).

For a complete, self-contained mathematical walkthrough anchored to Lean declaration names, see [`DERIVATION.md`](../../../studies/lj2d-crystallization/evidence/docs/DERIVATION.md). The full research manuscript source is [`paper/main.tex`](../../../studies/lj2d-crystallization/evidence/paper_archive/main.tex) (compiled locally to `paper/main.pdf` via `tectonic main.tex` with bibliography [`paper/refs.bib`](../../../studies/lj2d-crystallization/evidence/paper_archive/refs.bib)).

---

## Formal Proved Results

In units where the pair potential attains its minimum $-1$ at $r = 1$, the physical untruncated $(12,6)$ Lennard–Jones pair potential and $N$-particle energy for an injective configuration $X = \{x_1, \dots, x_N\} \subset \mathbb{R}^2$ are
$$V_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6} \quad (r > 0), \qquad E_{\mathrm{LJ}}(X) = \sum_{1 \le i < j \le N} V_{\mathrm{LJ}}\bigl(|x_i - x_j|\bigr), \qquad E_{\mathrm{LJ}}^*(N) = \inf_{|X| = N} E_{\mathrm{LJ}}(X).$$
For the triangular lattice $A_2 = \{m(1,0) + n(\tfrac12, \tfrac{\sqrt{3}}{2}) : m, n \in \mathbb{Z}\}$ with Epstein zeta sums $Z_{A_2}(6) = \sum_{(m,n)\ne(0,0)} (m^2+mn+n^2)^{-3}$ and $Z_{A_2}(12) = \sum_{(m,n)\ne(0,0)} (m^2+mn+n^2)^{-6}$, the unique energy-minimizing scale and bulk energy per particle are
$$a^* = \left(\frac{Z_{A_2}(12)}{Z_{A_2}(6)}\right)^{1/6} = 0.990193636287355\ldots, \qquad e_{\mathrm{tri}} = -\frac{Z_{A_2}(6)^2}{2\,Z_{A_2}(12)} = -3.382123478611066\ldots$$

1. **Unconditional strict atomic certificate and exact zero-gap equilibrium** ([`FinalUnconditionalTheorem.lean`](Lean/FinalUnconditionalTheorem.lean))
   - `FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate` constructs a single radial minorant $f_{\mathrm{LJ}}$ from a Laplace-split modulo-36 atomic interpolation system with exact rational origin parameters $c_{1,0} = c_{2,0} = 12471189/10^6$ and $C_1 = -C_2 = -116604/10^6$, solved via a contractive $21\text{D} + \ell^1(\mathcal{T};\mathbb{R}^2)$ Schur–Neumann fixed point ([`LJMod36Operators.lean`](Lean/LJMod36Operators.lean), [`LJOperatorNumericCert.lean`](Lean/LJOperatorNumericCert.lean)).
   - Inside the pure Lean kernel, $L^1$ cosine Fourier inversion and $L^1$ Poisson summation establish the exact equilibrium identity $\widehat{f_{\mathrm{LJ}}}(0) = 0$ and $-\tfrac12 f_{\mathrm{LJ}}(0) = e_{\mathrm{tri}}$ ([`LJA2ThetaPoisson.lean`](Lean/LJA2ThetaPoisson.lean), [`LJMod36PoissonDeriv.lean`](Lean/LJMod36PoissonDeriv.lean), [`LJMod36RawPoissonBridge.lean`](Lean/LJMod36RawPoissonBridge.lean)).
   - Pointwise nonnegativity of $\widehat{f_{\mathrm{LJ}}}$ on $\mathbb{R}^2$ and strict off-shell minorization $f_{\mathrm{LJ}}(\ell^{-1} x) < V_{\mathrm{LJ}}(|x|)$ for all $x \ne 0$ with $|x|^2 \notin \{m(a^*)^2 : m \in \mathcal{N}\}$ (where the positive modulo-36 shell set $\mathcal{N} = \{n \ge 1 : n \bmod 36 \in I\}$ excludes the origin $0$, with the 15-element residue set $I = \{0,1,3,4,7,9,12,13,16,19,21,25,27,28,31\}$) are certified purely inside the kernel across three regimes:
     - **Origin regime $(0, 1/25]$** ([`LJBoxCerts/Shard0.lean`](Lean/LJBoxCerts/Shard0.lean)): primal strict positivity on $(0, 1/25]$ and finite-block dual slope $\widetilde{J}_H'(s) \ge 44$ over $40$ subintervals on $(0, 1/25)$, transferred via `LJPeriodicUniquenessBridge.origin_slope_transfer_nonneg_right` to $J_H \ge 0$ on $[0, 1/25]$.
     - **Finite half-cell regime $[1/25, 29/2] = [0.04, 14.5]$** ([`LJBoxCerts/Shard1.lean`](Lean/LJBoxCerts/Shard1.lean)–[`Shard6.lean`](Lean/LJBoxCerts/Shard6.lean)): all 14 half-cells certified by **257 kernel-verified $160$-bit dyadic interval boxes** ($37 + 36 + 52 + 36 + 52 + 44 = 257$, discharged by `decide +kernel`).
     - **Unbounded tails $[14.5, \infty)$** ([`LJSineBarrier.lean`](Lean/LJSineBarrier.lean)): splits the periodic sine barrier $\Pi(s)$ into its anchor factor and the remaining 14 factors (`product_split`), combining a cubic-sine anchor slope lower bound (`slope_le`) with log-concavity of the 14-factor product (`log_rest_concave`) across all 15 cells of one 36-period (`cell_lower`) to certify exact rational barriers $\bar b = 3$ on $[14.5, 23)$ (`sineProduct_middle_lower`) and $\bar b = 54/1000$ on $[23, \infty)$ (`sineProduct_far_lower`), paired with `LJPeriodicUniquenessBridge.strict_tail_margins`.

2. **Universal bulk energy lower bound and exact thermodynamic limit** ([`FinalUnconditionalTheorem.lean`](Lean/FinalUnconditionalTheorem.lean))
   - `FinalUnconditionalTheorem.lj2d_unconditional_exact_crystallization` proves that for every $N \ge 1$ and every injective $X : \mathrm{Fin}\,N \to \mathbb{R}^2$,
     $$\frac{E_{\mathrm{LJ}}(X)}{N} \;\ge\; e_{\mathrm{tri}},$$
     and that $\lim_{N \to \infty} E_{\mathrm{LJ}}^*(N)/N = e_{\mathrm{tri}}$, approached asymptotically along explicit finite clusters of $a^* A_2$.

3. **Unconditional strict periodic global uniqueness** ([`FinalUnconditionalTheorem.lean`](Lean/FinalUnconditionalTheorem.lean), [`LJPeriodicUniquenessBridge.lean`](Lean/LJPeriodicUniquenessBridge.lean))
   - `FinalUnconditionalTheorem.lj2d_unconditional_periodic_global_uniqueness` proves that every periodic configuration $\mathcal{P} \subset \mathbb{R}^2$ (rank-2 period lattice, arbitrary motif size $M \ge 1$) with energy per particle equal to $e_{\mathrm{tri}}$ satisfies $\mathcal{P} = T(a^* A_2)$ for some Euclidean isometry $T$ of $\mathbb{R}^2$, with **no a priori restriction** on pair distances or lattice spacing.

4. **Quantitative off-shell pair-distance concentration and hard-core exclusion** ([`FinalStage4CrystallizationTheorem.lean`](Lean/FinalStage4CrystallizationTheorem.lean), [`LJFiniteExcessAndPacking.lean`](Lean/LJFiniteExcessAndPacking.lean))
   - For the admissible modulo-36 shell set $\mathcal{N} = \{n \ge 1 : n \bmod 36 \in I\}$ with $I = \{0,1,3,4,7,9,12,13,16,19,21,25,27,28,31\}$ and ordered off-shell pair set $\mathcal{B}(X; R_0, \delta) = \{(i,j) : i \ne j,\ |x_i - x_j| \le R_0,\ \forall m \in \mathcal{N},\ ||x_i - x_j| - a^*\sqrt{m}| \ge \delta\}$, `FinalStage4CrystallizationTheorem.lj2d_unconditional_pair_excess_concentration` proves that for every fixed $R_0 > 0, \delta > 0$ there exists $c = c(R_0, \delta) > 0$ with
     $$\#\mathcal{B}(X; R_0, \delta) \;\le\; \frac{2N}{c}\left(\frac{E_{\mathrm{LJ}}(X)}{N} - e_{\mathrm{tri}}\right).$$
   - Along every asymptotically optimal sequence $E_{\mathrm{LJ}}(X_N)/N \to e_{\mathrm{tri}}$ (writing $\eta_N := E_{\mathrm{LJ}}(X_N)/N - e_{\mathrm{tri}} \to 0$), `lj2d_unconditional_pair_excess_tendsto_zero` yields $\#\mathcal{B}(X_N; R_0, \delta) = O_{R_0,\delta}(N\eta_N) = o(N)$, simultaneously enforcing hard-core exclusion $|x_i - x_j| \ge a^* - \delta$ for all particles except at most $o(N)$ exceptional particles.

5. **Finite-$N$ local configuration crystallization** ([`FinalStage4CrystallizationTheorem.lean`](Lean/FinalStage4CrystallizationTheorem.lean), [`LJLocalRigidityAndVacancy.lean`](Lean/LJLocalRigidityAndVacancy.lean))
   - Along any asymptotically optimal sequence $(X_N)_{N \ge 1}$ with $E_{\mathrm{LJ}}(X_N)/N \to e_{\mathrm{tri}}$, writing $\mathcal{L}_R := a^* A_2 \cap \overline{B}_R(0)$:
     - **Exact non-shell ball convergence** (`lj2d_unconditional_local_crystallization_nonshell`): for every non-shell radius $R \notin \{|p| : p \in a^* A_2\}$ and every $\varepsilon > 0$, a $1 - o(1)$ fraction of sites $i$ have a linear isometry $Q_i \in O(2)$ and an exact bijection $\varphi : \mathcal{L}_R \xrightarrow{\sim} \{j : |x_j^{(N)} - x_i^{(N)}| \le R\}$ with $\varphi(0) = i$ and $|(x_{\varphi(p)}^{(N)} - x_i^{(N)}) - Q_i p| < \varepsilon$ (zero vacancies, zero interstitials, Hausdorff distance $< \varepsilon$).
     - **Arbitrary-radius $\varepsilon$-collar convergence** (`lj2d_unconditional_local_crystallization_collar`): for *every* $R > 0$ and $0 < \varepsilon < a^*/4$, a $1 - o(1)$ fraction of sites $i$ have $Q_i \in O(2)$, a subset $S$ with $\{j : |x_j^{(N)} - x_i^{(N)}| \le R - \varepsilon\} \subseteq S \subseteq \{j : |x_j^{(N)} - x_i^{(N)}| \le R + \varepsilon\}$, and a bijection $\varphi : \mathcal{L}_R \xrightarrow{\sim} S$ satisfying $\varphi(0) = i$ and $|(x_{\varphi(p)}^{(N)} - x_i^{(N)}) - Q_i p| < \varepsilon$. (The $\varepsilon$-collar is mathematically necessary at exact shell radii, as shown by uniformly dilated clusters $(1+1/N)Y_N$.)

6. **Empirical Palm functional weak convergence** ([`FinalStage4CrystallizationTheorem.lean`](Lean/FinalStage4CrystallizationTheorem.lean), [`LJEmpiricalPalmConvergence.lean`](Lean/LJEmpiricalPalmConvergence.lean))
   - Centering each configuration at a reference site $x_i$ ($0 \in X_N - x_i$) produces a rooted empirical Palm distribution: it is not $E(2)$-translation-invariant, and without rotational averaging its limit need not be $O(2)$-invariant (e.g. fixed-orientation triangular clusters). For any compactly supported continuous test functions $\varphi_1, \dots, \varphi_m \in C_c(\mathbb{R}^2)$ and any bounded continuous $F : \mathbb{R}^m \to \mathbb{R}$:
     - **Direct convergence for $O(2)$-orbit-invariant observables** (`lj2d_unconditional_palm_o2_invariant`): if $F(\Sigma_{A_2}(\varphi; Q)) = F(\Sigma_{A_2}(\varphi; I))$ for all $Q \in O(2)$, then the unaveraged empirical Palm average converges directly to $F(\Sigma_{A_2}(\varphi; I))$.
     - **$SO(2)$-averaged convergence for general bounded continuous cylinder functionals** (`lj2d_unconditional_palm_so2_averaged`): without any invariance assumption on $F$, averaging over rotations $R_\theta \in SO(2)$ converges to the rooted $O(2)$-invariant triangular-lattice Palm functional $\frac{1}{2\pi} \int_0^{2\pi} F(\Sigma_{A_2}(\varphi; R_\theta))\,\mathrm{d}\theta$.
     - **$SO(2) = O(2)$ lattice symmetry** (`lj2d_lattice_palm_so2_eq_o2`): the triangular lattice's $SO(2)$-average equals its full $O(2)$-average because horizontal reflection $J(u_1, u_2) = (u_1, -u_2)$ preserves $a^* A_2$ via the lattice involution $(m, n) \mapsto (m+n, -n)$.

7. **One-dimensional exact zero-gap companion theorem** ([`LJ1DExactZeroGap.lean`](Lean/LJ1DExactZeroGap.lean))
   - `LJ1DExactZeroGap.lj1d_exact_lower_bound` proves unconditionally—without any interval arithmetic—that for every $N \ge 1$ and every collision-free $X \subset \mathbb{R}$,
     $$\frac{E_1(X)}{N} \;\ge\; e_{\mathrm{tri}}^{(1)} \;=\; -\frac{\zeta(6)^2}{\zeta(12)} \;=\; -\frac{715}{691},$$
     attained in the limit along the equilibrium chain $a_1^* \{0, \dots, N-1\}$ (`latticeChain_energy_per_particle_tendsto`), via an explicit degree-13 rational band-limited spectrum $\widehat{F}_1(k) = k^2(1-k)^3 Q_8(k)$ on $[0,1]$ whose primal slack factorizes exactly as $\sin^2(\pi x)\,\mathrm{gapFactor}((2\pi x)^{-1}) > 0$ off $\mathbb{Z}$ (`F1D_gap_exact`).

---

## Prior Literature, Scope, and Trust Boundary

### Scholarly demarcation

- **OpenAI (September 2026)** (*An atomic certificate for triangular-lattice universal optimality*, OpenAI Math Preprint #090) proved unit-density universal optimality of $A_2$ for completely monotone potentials via a modulo-36 atomic Gaussian interpolation framework formalized in Lean 4. Because $V_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6}$ has a sign-changing Laplace density $\tilde{w}(\alpha) = C_{\mathrm{pos}}\alpha^5 - C_{\mathrm{neg}}\alpha^2$ and the crystallization problem is posed at free density, universal optimality for completely monotone potentials does not directly imply $(12,6)$ Lennard–Jones crystallization.
- **Matthew J. Colbrook (31 October 2026)** (Department of Applied Mathematics and Theoretical Physics, University of Cambridge; *"The bulk energy of the planar Lennard–Jones potential"*, [Zenodo record 23835694](https://zenodo.org/records/23835694), public preprint pending peer review and independent verification) adapted the atomic Gaussian interpolation family of OpenAI (2026) to the sign-changing Laplace density of the planar $(12,6)$ potential and obtained the bulk-energy lower bound and thermodynamic limit at free density via external computer-assisted interval-arithmetic verification programs and Fourier positivity inequalities. Our work shares the core analytic skeleton inherited from OpenAI (2026) and appearing in Colbrook (2026)—the modulo-36 admissible residue set, the two damping rates, the finite periodic plus non-periodic tail basis, a two-region tail split sharing the split points $14.5$ and $23$, and the Poisson-scaling derivative identity fixing $f(0)$—and makes no claim of originality for those shared architectural ingredients.

Our work was developed independently and contributes three distinct advances beyond the external-verifier bulk-energy bound:

1. **Zero external numerical trusted computing base (100% pure Lean 4.36.0 kernel):** Every constant (via Ewald splitting and Jacobi theta Poisson summation), operator norm, matrix inverse, $L^1$ Poisson summation, $257$-box half-cell enclosure, origin slope bound, and sine tail barrier is formally verified inside the Lean 4.36.0 kernel using only `{propext, Classical.choice, Quot.sound}`. Two external zero-oracle Python interval verifiers built on **independent interval-arithmetic engines** ([`scripts/19_phase1a_rigorous_iv_verifier.py`](../../../studies/lj2d-crystallization/evidence/scripts/19_phase1a_rigorous_iv_verifier.py) using 55-digit / 186-bit `mpmath` outward-rounded interval arithmetic vs. [`scripts/23_independent_dyadic_iv_crosscheck.py`](../../../studies/lj2d-crystallization/evidence/scripts/23_independent_dyadic_iv_crosscheck.py) using 200-bit pure-integer dyadic arithmetic, sharing the Lean-source parsing/transcription helper and cross-comparing their exported outputs) lie strictly **outside** the trusted computing base as external cross-checks.
2. **Unconditional strict periodic global uniqueness:** Proved purely inside the Lean 4.36.0 kernel for all periodic configurations of arbitrary motif size, without any a priori distance-class or lattice-spacing hypothesis.
3. **Unconditional quantitative finite-$N$ structural and empirical Palm crystallization (plus exact 1D companion):** Proved purely inside the Lean 4.36.0 kernel for arbitrary asymptotically optimal finite sequences $(X_N)$, including quantitative off-shell pair concentration, exact non-shell and $\varepsilon$-collar local bijections, and direct ($O(2)$-invariant) plus $SO(2)$-averaged empirical Palm weak convergence, together with the exact closed-form 1D theorem $-715/691$.

### Honest scope and what is not claimed

- **Polycrystalline grains and $o(N)$ defects:** In the finite-$N$ local configuration and empirical Palm theorems, the local orientation $Q_i \in O(2)$ is permitted to vary with the reference particle $i$. Consequently, these results explicitly allow finite-$N$ asymptotically optimal configurations to decompose into **macroscopic polycrystalline grains** of distinct orientations separated by **$o(N)$ boundary and grain-boundary defects**. We make **no claim** that an individual finite-$N$ global ground state forms a globally rigid, defect-free monocrystal across the entire plane; global monocrystalline rigidity and sharp $O(\sqrt{N})$ Wulff surface-energy asymptotics remain open problems.
- **Diagnostics outside the theorem dependency chain:** Companion numerical studies documented in [`paper/main.tex`](../../../studies/lj2d-crystallization/evidence/paper_archive/main.tex)—namely the 40-digit finite-block scan on 239 sample points for $(2m,m)$ exponents $m \in \{4, 5, 7, 8, 10\}$ (no tail proof or lower bound asserted), the double-precision Delaunay flat-triangle counterexample at $m=6$, and the three-dimensional `float64` two-point Fourier linear-program diagnostic leaving a gap of $0.52050$ below $e_{\mathrm{HCP}} = -8.611071$—are strictly observations and diagnostics; none enters the proof of any theorem.

---

## Directory Layout

| Subsystem / Asset | Modules | Public Theorems | Lines | Key Tracked Files |
|---|---:|---:|---:|---|
| Foundations, Bochner kernel, 1D exact theorem & analytic bridge | 5 | 209 | 3,290 | [`LJBochnerKernel.lean`](Lean/LJBochnerKernel.lean), [`LJMod36AtomicCert.lean`](Lean/LJMod36AtomicCert.lean), [`LJ1DExactZeroGap.lean`](Lean/LJ1DExactZeroGap.lean), [`LJ2DExplicitCertSoundness.lean`](Lean/LJ2DExplicitCertSoundness.lean), [`LJ2DAnalyticBridgeAndUniqueness.lean`](Lean/LJ2DAnalyticBridgeAndUniqueness.lean) |
| 160-bit kernel interval engine, Ewald splitting & lattice constants | 5 | 290 | 4,459 | [`LJKernelIV.lean`](Lean/LJKernelIV.lean), [`LJA2ThetaPoisson.lean`](Lean/LJA2ThetaPoisson.lean), [`LJEwaldConstants.lean`](Lean/LJEwaldConstants.lean), [`LJEwaldData.lean`](Lean/LJEwaldData.lean), [`LJEwaldSpectral.lean`](Lean/LJEwaldSpectral.lean) |
| Modulo-36 spectrum, 21D+tail contraction & $L^1$ Poisson bridge | 6 | 727 | 11,884 | [`LJMod36Spectral.lean`](Lean/LJMod36Spectral.lean), [`LJMod36Operators.lean`](Lean/LJMod36Operators.lean), [`LJMod36PoissonDeriv.lean`](Lean/LJMod36PoissonDeriv.lean), [`LJMod36RawPoissonBridge.lean`](Lean/LJMod36RawPoissonBridge.lean), [`LJOperatorWitnessData.lean`](Lean/LJOperatorWitnessData.lean) (224 public data defs), [`LJOperatorNumericCert.lean`](Lean/LJOperatorNumericCert.lean) |
| Kernel box certificates, sine barriers & bulk/periodic assembly | 12 | 150 | 5,034 | [`LJBoxCerts/Common.lean`](Lean/LJBoxCerts/Common.lean), [`CollapsedData.lean`](Lean/LJBoxCerts/CollapsedData.lean), [`Shard0.lean`](Lean/LJBoxCerts/Shard0.lean)–[`Shard6.lean`](Lean/LJBoxCerts/Shard6.lean), [`LJSineBarrier.lean`](Lean/LJSineBarrier.lean), [`LJPeriodicUniquenessBridge.lean`](Lean/LJPeriodicUniquenessBridge.lean), [`FinalUnconditionalTheorem.lean`](Lean/FinalUnconditionalTheorem.lean) |
| Finite-$N$ statistical, local configuration & empirical Palm crystallization | 5 | 112 | 2,061 | [`LJStage4Defs.lean`](Lean/LJStage4Defs.lean), [`LJFiniteExcessAndPacking.lean`](Lean/LJFiniteExcessAndPacking.lean), [`LJLocalRigidityAndVacancy.lean`](Lean/LJLocalRigidityAndVacancy.lean), [`LJEmpiricalPalmConvergence.lean`](Lean/LJEmpiricalPalmConvergence.lean), [`FinalStage4CrystallizationTheorem.lean`](Lean/FinalStage4CrystallizationTheorem.lean) |
| **Total Lean production suite** | **33** | **1,488** | **26,728** | + **224** public data defs; **10/10** exact zero-extra-hypothesis flagship signatures PASS ([`verify_all.sh`](../../../studies/lj2d-crystallization/evidence/scripts/verify_all.sh), [`verify_all_axioms.log`](../../../studies/lj2d-crystallization/evidence/logs/verify_all_axioms.log)) |
| Documentation & manuscript | — | — | — | [`DERIVATION.md`](../../../studies/lj2d-crystallization/evidence/docs/DERIVATION.md), [`paper/main.tex`](../../../studies/lj2d-crystallization/evidence/paper_archive/main.tex), [`paper/refs.bib`](../../../studies/lj2d-crystallization/evidence/paper_archive/refs.bib) |
| External interval cross-checks (outside TCB) | — | — | — | [`19_phase1a_rigorous_iv_verifier.py`](../../../studies/lj2d-crystallization/evidence/scripts/19_phase1a_rigorous_iv_verifier.py), [`23_independent_dyadic_iv_crosscheck.py`](../../../studies/lj2d-crystallization/evidence/scripts/23_independent_dyadic_iv_crosscheck.py), [`24_generate_lean_kernel_certs.py`](../../../studies/lj2d-crystallization/evidence/scripts/24_generate_lean_kernel_certs.py) |

---

## Reproduction & Verification

**Dependencies:**
- **Lean kernel suite:** `leanprover/lean4:v4.36.0` (pinned in the repository root [`lean-toolchain`](../../../lean-toolchain)) with Mathlib dependencies available via `lake`.
- **Manuscript PDF:** `tectonic` (TeX engine).
- **External Python cross-checkers (optional, outside TCB):** `python3` with `mpmath` (e.g., `mpmath` 1.3.0) for `scripts/19_phase1a_rigorous_iv_verifier.py`; `scripts/23_independent_dyadic_iv_crosscheck.py` uses the Python standard library only.

Run all commands below from this directory (`Conjectures/LJCrystallization`):

```bash
# Full clean rebuild, static hygiene audit, Lean-Environment .thmInfo enumeration,
# transitive axiom verification (standard 3 axioms only), and 10/10 exact signature check
bash Lean/verify_all.sh --rebuild

# Audit already-compiled .olean artifacts; if any .lean source has a newer mtime than
# its installed .olean, verify_all.sh automatically triggers a strict temporary-directory
# rebuild and verifies byte-for-byte .olean identity without overwriting installed artifacts
bash Lean/verify_all.sh
```

To compile the manuscript source [`paper/main.tex`](../../../studies/lj2d-crystallization/evidence/paper_archive/main.tex) into `paper/main.pdf` in a subshell (preserving the current working directory so subsequent `scripts/` relative paths remain valid):

```bash
(cd paper && tectonic main.tex)
```

To run the external interval cross-checkers (strictly outside the Lean kernel TCB):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/19_phase1a_rigorous_iv_verifier.py
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/23_independent_dyadic_iv_crosscheck.py
```

---

## References

- M. J. Colbrook, *The bulk energy of the planar Lennard–Jones potential*, Department of Applied Mathematics and Theoretical Physics, University of Cambridge, Zenodo preprint [23835694](https://zenodo.org/records/23835694) (31 October 2026; public preprint, pending peer review and independent verification).
- OpenAI, *An atomic certificate for triangular-lattice universal optimality*, OpenAI Math Preprint #090 (26 September 2026), Lean 4 sources at [github.com/openai/math](https://github.com/openai/math).
- H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and M. Viazovska, *Universal optimality of the $E_8$ and Leech lattices and interpolation problems for radial Schrödinger operators*, Invent. Math. **228** (2022), 719–801.
- H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math. Soc. **20** (2007), 99–148.
- X. Blanc and M. Lewin, *The crystallization conjecture: a review*, EMS Surv. Math. Sci. **2** (2015), 255–306.
- F. Theil, *A proof of crystallization in two dimensions*, Comm. Math. Phys. **262** (2006), 209–236.
- C. S. Gardner and C. Radin, *The infinite-volume ground state of the Lennard-Jones potential*, J. Stat. Phys. **20** (1979), 719–724.
- L. Bétermin and P. Zhang, *Minimization of energy per particle among Bravais lattices in $\mathbb{R}^2$: Lennard-Jones and Thomas-Fermi cases*, Commun. Contemp. Math. **17** (2015), 1450049; L. Bétermin, *Optimality of the triangular lattice for Lennard-Jones type lattice energies: a computer-assisted method*, J. Phys. A **56** (2023), 145204.

## License

Released under the [Apache-2.0](../../../LICENSE) license as part of `FormalChem`.

## Attribution

Contributors (GitHub archive): Keqin Hu. Human academic responsibility: Keqin Hu (Oasis Era, `hkq@lvzhou.tech`).
