# Quantitative Hohenberg–Kohn Stability and Sobolev-Domain $v$-Representability for Three-Dimensional Coulomb Systems

This directory contains the companion research manuscript, Lean 4 formal certificate suite, pure-CPU numerical verification scripts, and continuum PDE handoff specifications for three-dimensional quantitative Hohenberg–Kohn (HK) stability and $v$-representability of many-electron Coulomb systems on exact Sobolev and weighted open-space domains:

- **Periodic torus $\mathbb{T}^3$:** Global **ensemble** $v$-representability $\mathcal{V}_{\mathrm{ens}}^+(\lambda) = \mathcal{W}_+$ holds on the strictly positive Sobolev density cone $\mathcal{W}_+ := \{\rho \in W^{2,p}(\mathbb{T}^3; \mathbb{R}) : \rho > 0,\ \int_{\mathbb{T}^3} \rho = N\}$ ($p \in (2, 3)$) for potentials in $L^p_0(\mathbb{T}^3)$, while a global **pure-state** real-analytic diffeomorphism holds for $N = 1$ and interacting $N = 2$ spin-singlets, and non-interacting $q = 2$, even $N \ge 2$, $\lambda = 0$ systems are pure-state $v$-representable throughout $\mathcal{W}_+$ (Theorem 8C(3)(iii)). For degenerate ground-state regimes—specifically for $q = 1, N \ge 2$ (including spinless $N = 2$ and $N \ge 3$), for $q = 2$, odd $N \ge 3$ at $\lambda = 0$, and for interacting $\lambda > 0$ at $N \ge 3$ (including $q = 2$, even $N \ge 4$ at every $\lambda > 0$), as classified in Theorems 8C–8D—this work explicitly constructs non-empty $W^{2,p}$-open sets of strictly ensemble-only densities.
- **Open space $\mathbb{R}^3$:** This work establishes both explicit non-$v$-representability barriers (slow algebraic/stretched-exponential tails for strictly bound states with $I_1 > 0$ in decaying potentials $v \in L^{3/2} + L^\infty_0$ by Theorem 9B(2)(a), local negative-curvature/cusp obstructions, and $3N$-dimensional Carleman exclusion of all fixed Gaussians) and exact non-Moreau–Yosida $v$-representability for decaying physical potentials $v \in L^p(\mathbb{R}^3) + L^\infty_0(\mathbb{R}^3)$ ($p \in (2, 3)$) on explicit weighted exponential-corridor subsets (alongside Zhislin-penalized Moreau–Yosida density approximation on $\mathcal{I}_N(\mathbb{R}^3)$).

For a complete, GitHub-readable mathematical walkthrough of Theorems 1–11B anchored to exact Lean 4 theorem names, see [`docs/DERIVATION.md`](../../../studies/coulomb-hk-vrep/evidence/docs/DERIVATION.md).

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **114 public kernel-verified declarations** across **9 core Lean 4 modules** (excluding **27 `private` helper lemmas**; plus **1 retained standalone algebraic-witness file** exporting 8 elementary identities superseded by `W4_5_3DCoulombCertificates.lean`), compiling with `-DwarningAsError=true`, and **standard axioms only** (`{propext, Classical.choice, Quot.sound}`). The continuum PDE pillars underlying Theorem 4E(1), Theorems 8A(1)–(2) and 8B(1)–(4) are *reported by its authors* as unconditionally formalized in the separate companion Lean 4.36 repository `FormalChem-PDE` (Milestones 1–4, release `v0.1.0-m4`); that repository is **not part of this checkout and cannot be verified here**. In this repository the continuum PDE inputs are proved analytically in `paper/main.tex` §13, which lists them as *not formalized* in this Lean suite.

---

## Scope & Relation to Non-$v$-Representability Counterexamples

The $v$-representability results in this work apply to the strictly positive Sobolev cone $\mathcal{W}_+ \subset W^{2,p}(\mathbb{T}^3)$ ($p \in (2, 3)$) on $\mathbb{T}^3$ and to explicit weighted exponential-corridor and regional subsets on $\mathbb{R}^3$, rather than to the full $N$-representable Lieb set $\mathcal{I}_N = \{\rho \ge 0 : \sqrt{\rho} \in H^1,\ \int \rho = N\}$. General $N$-representable densities possessing only $\sqrt{\rho} \in H^1$ regularity or allowing density zeros allow classical non-$v$-representable counterexamples (Englisch–Englisch 1983, Chayes–Chayes–Ruskai 1985, Lammert 2007, Penz–Tellgren–Csirik–Ruggenthaler–Laestadius 2023). Furthermore, ensemble mixtures within certain degenerate ground-state eigenspaces produce strictly ensemble-only (non-pure-state $v$-representable) densities: ground-state degeneracy alone is not sufficient (for example, non-interacting spin-$\frac{1}{2}$ even-$N$ systems allow coherent Slater–Condon purification throughout $\mathcal{W}_+$, and within an isolated single-spin multiplet $\mathcal{L}_S \otimes V_S$ the pure-state rank bound $\operatorname{rank} C_\Psi \le 2(2S+1)$ applies to the real-symmetrized spatial density matrix $C$, so every mixture with $\operatorname{rank} C \le 2(2S+1)$ shares its density with a pure ground state in $\mathcal{L}_S \otimes V_S$), whereas whenever an isolated single-spin multiplet $\mathcal{L}_S \otimes V_S$ satisfies both $d > 2(2S+1)$ and surjectivity of the traceless spatial compression $S_\lambda$ (equivalently injectivity of $S_\lambda^*$), its isotropic ensemble density stays at positive distance from all pure-state densities in $\mathcal{L}_S \otimes V_S$ (Theorem 8D(1)(i)) and fails to be pure-state $v$-representable—generating non-empty $W^{2,p}$-open strictly ensemble-only sets in the constructions of Theorems 8C–8D.

---

## Summary of Results

Working in three-dimensional Sobolev density norms that retain two spatial derivatives—$W^{2,p}_0(\mathbb{T}^3)$ ($p \in (2, 3)$) and $H^2_0(\mathbb{T}^3)$ on the torus, and weighted/regional Sobolev spaces on $\mathbb{R}^3$—the companion manuscript [`paper/main.tex`](../../../studies/coulomb-hk-vrep/paper/main.tex) (60 pages; compiles to `paper/main.pdf` via Tectonic or `pdflatex`) and its formal certificates cover six main areas:

1. **Local periodic quantitative HK stability and Weyl essential spectrum (Theorems 1–3):** At any simple strictly positive ground state on $\mathbb{T}^3$ with $v_0, w \in L^p(\mathbb{T}^3)$ ($p \in (2, 3)$, covering 3D periodic point-nucleus Coulomb potentials and singular repulsion $w = G_{\mathbb{T}^3}$), the kinetic-scaled linear response decomposes as $A_{v_0}^\lambda = (-\frac{1}{2}\Delta)(-\chi_{v_0}^\lambda) = M_{2\rho_{v_0}} + K_{v_0}^\lambda$ ($K_{v_0}^\lambda$ compact). Its symmetrization $S_{v_0}^\lambda$ satisfies $\sigma_{\mathrm{ess}}(S_{v_0}^\lambda) = [2\min\rho_{v_0}, 2\max\rho_{v_0}]$, yielding a local real-analytic bi-Lipschitz diffeomorphism, open-neighborhood pure-state $v$-representability, Fréchet real-analyticity of $v_{\mathrm{xc}}[\rho]$ (whenever the reference density $\rho_{v_0}$ is simultaneously a non-degenerate interacting and a non-degenerate Kohn–Sham ground-state density), and global Lipschitz/tubular diffeomorphisms on compact strata.
2. **Open-space $\mathbb{R}^3$ instability, weighted spectrum, and unconditional stability (Theorems 4A–4F, 5A–5D):** Proves that $\inf_{\mathbb{R}^3}\rho = 0$ forces $0 \in \sigma_{\mathrm{ess}}(S_{v_0}^\lambda)$ and destroys unweighted stability; develops density-weighted (Bakry–Émery-type) symmetrization ($\sigma_{\mathrm{ess}} = \{2\}$; a density-weighted Laplacian, not the classical $\Gamma_2$ Bakry–Émery criterion); proves the Poincaré gap (H1) unconditionally, constructs a closed-shell nodal-plane counterexample to (H2), eliminates (H2) via a closable Friedrichs lower form bound ($\inf\sigma_{\mathrm{ess}} \ge 2$), verifies (H3) analytically for Kohn–Sham molecules, interacting $N = 2$ spin-singlets, and large-$Z/\lambda$ spherically symmetric $N \ge 3$ Coulomb atoms (the Lean lemmas `agmon_two_particle_hs_exponent_margins` and `agmon_two_electron_singlet_unconditional` are only real-linear algebraic post-processing of the exponent-margin inequalities, not the analytic Agmon/PDE proof); establishes three unconditional full-space quantitative HK bounds in $X_{12}$, $X_\Psi$, and $\omega$-weighted $H^{-1}(\mathbb{R}^3)$ (Theorem 4E); and establishes bounded-region, weighted nonlinear Lipschitz stability, and empty-interior $W^{2,p}(\mathbb{R}^3)$ surjectivity barriers (Theorems 5A–5D).
3. **Degeneracy-tolerant global bounds (Theorems 6A–6D):** Global Bregman–operator-square $H^{-1}$ bounds, explicit-constant Carleman sublevel and Wasserstein-$W_2$ stability, exact $O(\varepsilon)$ linear convergence of $H^2_0$-Moreau–Yosida inversion on $\mathbb{T}^3$, and Birman–Schwinger continuum-edge stability radii.
4. **Global torus $v$-representability and complete $q \in \{1, 2\}$ pure-vs-ensemble classification (Theorems 7A–7C, 8A–8D, Lemmas 8D.A–8D.B):** Harmonic-map Bochner–Hardy ($\lambda = 0$) and unweighted fiber-operator square + logarithmic thermal cutoff (all $\lambda \ge 0$, including singular $w = G_{\mathbb{T}^3}$ and essentially bounded-below $w \in L^3$) a priori estimates prove that the canonical Gibbs map $D_\beta : L^p_0(\mathbb{T}^3) \xrightarrow{\sim} \mathcal{W}_+$ is a global real-analytic diffeomorphism, $v_\beta \to v_*$ strongly in $L^p_0$ as $\beta \to \infty$, $\mathcal{V}_{\mathrm{ens}}^+(\lambda) = \mathcal{W}_+$ globally for all $N \ge 1, q \in \{1, 2\}, \lambda \ge 0$, and interacting $N = 2$ spin-singlets have a global pure-state diffeomorphism. An interacting pure-state rank dichotomy ($\operatorname{rank} C_\Psi \le 2(2S+1)$), periodic heat-kernel translation criterion, six-chamber $K_6$/$O_h$ shells, and six-site octahedron extended Hubbard splitting classify pure-state versus strictly ensemble-only $W^{2,p}$-open sets across every $(N, q, \lambda)$—including the interaction-induced breaking of non-interacting Slater–Condon purification for $q = 2$, even $N \ge 4$, at every $\lambda > 0$.
5. **Global open-space $\mathbb{R}^3$ $v$-representability, barriers, and classification (Theorems 9A–9C):** Exact Lieb constrained-search attainment without mass escape; Zhislin-penalized Moreau–Yosida density ($W_{\alpha,\eta}(x) = -\eta(1+|x|^2)^{-\alpha/2}$, $\alpha \in (0, 1)$) yielding exact-mass, globally $W^{2,p}(\mathbb{R}^3)$ ($1 \le p \le 3$) isolated bound-state ensemble approximations dense in $\mathcal{I}_N(\mathbb{R}^3)$ simultaneously in $L^1 \cap L^3$ and in $F_N^\lambda$; universal distributional ensemble Levy–Perdew–Sahni barriers, $3N$-dimensional sub-quadratic Carleman Gaussian exclusion ($b_p = \frac{8p-12}{7p-12} < 2$), and multi-center Coulomb Froese–Herbst super-exponential exclusion; and complete open-$\mathbb{R}^3$ bound-state pure-vs-ensemble classification with $C_c^\infty(\mathbb{R}^3)$ witnesses and strict Levy–Lieb gaps.
6. **Unconditional 3D Coulomb Almgren sublevel bounds, polar Carleman lower bounds, and exact non-Moreau–Yosida open-$\mathbb{R}^3$ inversion (Theorems 10A–11B, Corollary 10A):** Unconditional power-law sublevel-set measure bound $|\{X \in \Omega^N : |\Psi(X)| \le \varepsilon\}| \le C_{\mathrm{Carl}}\varepsilon^{\alpha_*}$ for singular 3D Coulomb systems (discharging Theorem 6B's sublevel-set measure hypothesis unconditionally in Corollary 10A, while retaining $\Delta v \in W^{1,\infty}$ and the remaining Theorem 6B premises); unconditional arbitrary-$N$ directional unit-ball exponential lower bounds $\int_{B_1(x)}\rho \ge c\exp(-C(1+|x|)^2(\log(2+|x|))^2)$ via an exact $3N$-dimensional polar Carleman identity; global non-Moreau–Yosida bijection $\mathcal{V}_{\mathrm{bd}, p}^{\mathbb{R}^3}(N) = \mathcal{W}_{\mathrm{bd}, p}^{\mathbb{R}^3}(N)$ and Coulomb-tail-matched $V_{\mathrm{nuc}} + L^p$ corridors for $N = 1$ and singlet $N = 2$ KS; and on any Zhislin-binding nuclear background ($Z_{\mathrm{tot}} > \lambda(N - 1)$), global strict HVZ binding, local diffeomorphism of the finite-rank augmented regional Laplacian (sharp against a 3D $l = 1$ harmonic-variation kernel), properness of the ensemble graph projection via Riesz cluster projections, and, for $N = 1$ on the unit ball $B_1(0)$, an exact positive-branch Dirichlet-to-Neumann characterization with local infinite codimension and Hydrogen $2s$ exclusion.

---

## Scope, Trust Boundary, and Relationship to `FormalChem-PDE`

This suite separates abstract/finite Lean 4 certificates from continuum 3D many-body PDE formalization and numerical illustrations:

- **Kernel-verified in this Lean 4.36.0 suite (`Conjectures/CoulombHKVRep/`):** The **114 public theorems** across the 9 core modules verify the abstract Banach/Hilbert Fredholm, Weyl, Peetre, Bregman, Carleman, proximal, and topological engines; the algebraic Sobolev/Agmon/Bochner–Hardy/Carleman exponent and absorption inequalities (not the analytic Sobolev, Agmon, or Carleman estimates themselves); finite complex/rational/matrix spectral certificates (7-mode Coulomb star model, $A_{\mathrm{oct}}$, $L_{K_6}$, rank-$\le 2h$ Frobenius bounds); the compact-set Lagrange–Remez monic polynomial sublevel measure bound; exact polar Carleman weight derivatives and absorption; and exact improper-FTC Lebesgue integrals for the Hydrogen DtN threshold $-\frac{177}{992} < -\frac{1}{8}$. Continuum PDE inputs (self-adjointness, compactness of $K$, UCP injectivity, elliptic regularity, Feynman–Kac positivity, Rellich/Morrey–Nirenberg PDE passages) enter these modules as explicit hypotheses.
- **Reported by its authors as unconditionally kernel-verified in the separate companion Lean 4.36 repository `FormalChem-PDE` (Milestones 1–4 / Pillars A–D, release `v0.1.0-m4`) — *not present in this checkout, unverified here*:** Built on `leanprover/lean4:v4.36.0`, `Mathlib v4.36.0`, and `TauCeti v4.36.0` (38 library modules (56,365 LOC) plus the 1,645-LOC axiom-audit script (58,010 LOC total), 163 `BinderInfo`-checked full-type contracts, standard axioms only), `FormalChem-PDE` is reported to formalize unconditionally the continuous 3D many-body Coulomb PDE pillars:
  - $\mathbb{R}^{3N}$ antisymmetric $H^1_{\mathrm{as}}$, full $L^{3/2} + L^\infty$ potential space, 3D nuclear & pair Hardy inequalities, and Friedrichs multi-center Coulomb Hamiltonians (Milestone 1 / Pillar A);
  - Periodic $\mathbb{T}^3$ Mihlin–Calderón–Zygmund isomorphism (`negHalfLaplacianCLE`), explicit periodic Coulomb Green's function, Kato–Rellich periodic many-body Hamiltonians ($2 \le p < 3$), physical-space Eq. (8A.9), and all-$N$ density identity Eq. (1.1) (Milestone 2 / Pillar B);
  - Pure-Cartesian $3N$-dimensional **Garrigue Carleman strong unique continuation** (`garrigue_ucp_euclidean`) and local scalar $H^2_{\mathrm{loc}}$ UCP (`HasLocalScalarUCP`), unconditionally discharging `HasUniqueContinuation` and `HasPeriodicUniqueContinuation` (Milestone 3 / Pillar C);
  - Discrete-time Trotter–Jensen **singular 3D periodic Coulomb Feynman–Kac positivity-improving semigroup** ($w = G_{\mathbb{T}^3}$ and essentially bounded-below $w \in L^3$) and Reed–Simon Perron–Frobenius singlet strict positivity, unconditionally discharging `HasStrictPositivitySingletGroundState` (Milestone 4 / Pillar D);
  - the claimed **unconditional continuum closure** (`UnconditionalDFT.lean`) of **Theorem 4E(1)** (on Garrigue $L^p + L^\infty$, $p > 2$, and multi-center 3D Coulomb), **Theorem 8A(1)–(2)**, and **Theorem 8B(1)–(4)**.

  *Reconciliation with `paper/main.tex` §13:* that section lists the continuum PDE inputs — including the periodic Mihlin–Calderón–Zygmund theory, the $3N$-dimensional Carleman estimates, the singular periodic Coulomb Feynman–Kac positivity, and the Gibbs diffeomorphism — as proved analytically and **not formalized**; the verified Lean content of the present repository is the Tier 1a suite above. The `FormalChem-PDE` claims cannot be audited from this checkout.
- **Higher-order continuum PDE theorems (proved analytically in [`paper/main.tex`](../../../studies/coulomb-hk-vrep/paper/main.tex); planned in `FormalChem-PDE` Milestones 5–7):** Full continuum PDE formalization of Theorems 4E(2)–(3), 4F, and 8C (Milestone 5 / Pillar E), Theorem 8D and Lemmas 8D.A–8D.B (proposed as Milestone 5b / Pillar E+ in this directory's handoff specification `docs/FORMALCHEM_PDE_HANDOFF_SPEC.md`, and scheduled under Milestone 6 / Pillar F alongside open-$\mathbb{R}^3$ Theorems 9A–9C in `FormalChem-PDE`'s `ROADMAP.md`), open-$\mathbb{R}^3$ Theorems 9A–9C (Milestone 6 / Pillar F), and Theorems 10A–11B (Milestone 7 / Pillar G, reusing `HasLocalScalarUCP` from Milestone 3) is specified in `docs/FORMALCHEM_PDE_HANDOFF_SPEC.md` and has not yet been formally verified in `FormalChem-PDE`.
- **Supporting numerical computations (`scripts/`, `logs/`):** The 12 pure-CPU Python scripts provide finite-dimensional spectral, radial-grid, and Gaussian-Galerkin cross-checks accompanying the proofs; they do not substitute for continuum analysis or kernel verification.

---

## Directory Layout and Lean 4 Module Table

### Core Lean 4.36.0 Modules (`Conjectures/CoulombHKVRep/`)

Every module below compiles cleanly with `-DwarningAsError=true`, and standard axioms `{propext, Classical.choice, Quot.sound}`:

| File | Namespace | Lines | Public Thms | Private Helpers | Axiom Profile | Primary Mathematical Scope |
|---|---|---:|---:|---:|---|---|
| [`W4_5_BanachFredholmHK.lean`](W4_5_BanachFredholmHK.lean) | `W4_VRepTDDFT.BanachHK` | 246 | 9 | 0 | `standard_only` | Fredholm compact-perturbation isomorphism, local bi-Lipschitz & real-analytic inverse, $v_{\mathrm{xc}}$ analyticity, compact strata, Peetre lower bound (Thms 1–3, 5B) |
| [`W4_5_SpectralBandAndBlowup.lean`](W4_5_SpectralBandAndBlowup.lean) | `W4_VRepTDDFT.SpectralBand` | 234 | 9 | 1 | `standard_only` | Weyl sequences, compact weak-to-norm nullity, unweighted $\inf\rho = 0$ breakdown & blow-up, Bakry–Émery weighted $2I$, 3D Coulomb Sobolev exponents (Thms 1–2, 4A–4B) |
| [`W4_5_3DCoulombCertificates.lean`](W4_5_3DCoulombCertificates.lean) | `W4_VRepTDDFT.CoulombCert` | 384 | 24 | 4 | `standard_only` | Complex $p$-shell rank deficiency, $C^\infty$ non-analytic two-site Bloch switch-on, exact 7-mode rational Coulomb star diagonalization & sharp coercivity $2/125$ |
| [`W4_5_BregmanCarlemanOT.lean`](W4_5_BregmanCarlemanOT.lean) | `W4_VRepTDDFT.BregmanCarlemanOT` | 292 | 10 | 2 | `standard_only` | Bregman–Rayleigh–Ritz identity, operator-square $H^{-1}$ bound, Carleman sublevel optimization, $N$-particle Pythagorean variance, $H^2_0$-MY contraction & $O(\varepsilon)$ rate (Thms 6A–6C) |
| [`W4_5_Stage3GlobalAndOpenR3.lean`](W4_5_Stage3GlobalAndOpenR3.lean) | `W4_VRepTDDFT.Stage3` | 264 | 12 | 4 | `standard_only` | $3\times 3$ Gram & Bochner–Hardy $\frac{1}{24}$ margin, harmonic-map exponents, Friedrichs lower-form coercivity, 2-particle Agmon margins, nodal-plane blow-up, Bregman–Neumann step, $L^p$-MY & topological surjectivity (Thms 4C–4D, 5C, 7A–7C) |
| [`W4_5_Stage4InteractingGlobal.lean`](W4_5_Stage4InteractingGlobal.lean) | `W4_VRepTDDFT.Stage4` | 342 | 14 | 0 | `standard_only` | Fiber-square $\frac{1}{4}$-coefficient identity, quadratic & logarithmic absorption, two-state $X_{12}$ & form-equivalence witnesses, finite cancellation (4E.5), ionization ratios & exchangeable obstructions, Gibbs log-mean positivity, rank-4 obstruction & Slater–Condon purification (Thms 4E–4F, 8A–8C) |
| [`W4_5_Stage5InteractingPureVsEnsemble.lean`](W4_5_Stage5InteractingPureVsEnsemble.lean) | `W4_VRepTDDFT.Stage5` | 332 | 12 | 1 | `standard_only` | Real-symmetrized rank-$\le 2h$ dichotomy & Frobenius gap $(d-r)/(rd)$, exact $A_{\mathrm{oct}}$ & $L_{K_6}$ spectra, octahedron second-order splitting $(U-V_2)^2/(54t)$ & pure-Hubbard channel sums, heat-kernel gap obstruction, transversal block injectivity, odd-$N$ spin parity (Thm 8D, Lems 8D.A–8D.B) |
| [`W4_5_Stage6OpenR3GlobalVRep.lean`](W4_5_Stage6OpenR3GlobalVRep.lean) | `W4_VRepTDDFT.Stage6` | 224 | 12 | 0 | `standard_only` | Zhislin asymptotic binding dominance, proximal dual-norm monotonicity & subgradient bounds, regularized LPS kinetic & tail/cusp barriers, sub-quadratic Carleman exponent $b_p = \frac{8p-12}{7p-12} < 2$, Froese–Herbst quadratic floor, Levy–Lieb spectral gap, open-$\mathbb{R}^3$ cutoff dominance (Thms 9A–9C) |
| [`W4_5_Stage7UnconditionalCarlemanAndOpenVRep.lean`](W4_5_Stage7UnconditionalCarlemanAndOpenVRep.lean) | `W4_VRepTDDFT.Stage7` | 690 | 12 | 15 | `standard_only` | Lagrange–Remez monic polynomial sublevel bound $\mathrm{vol}(K) \le 2e\,t^{1/n}$, Almgren monotonicity & solid-ball doubling, scale-invariant holomorphic ratio, tube-Remez optimization & Cor 10A composition, polar Carleman derivatives & absorption, cutoff-fiber $\frac{31}{320}$ margin, Coulomb-tail cancellation, Zhislin Coulomb binding, exact improper-FTC DtN threshold $-\frac{177}{992}$ & $2s$ exclusion (Thms 10A–11B, Cor 10A) |
| **Core Total (9 modules)** | | **3,008** | **114** | **27** | `standard_only` | |
| [`W4_5_AlgebraicWitnesses.lean`](W4_5_AlgebraicWitnesses.lean) *(retained standalone)* | `W4_VRepTDDFT` | 131 | 8 | 0 | `standard_only` | Zero-import elementary real $p$-shell & lattice branching identities (superseded by `W4_5_3DCoulombCertificates.lean`) |
| **All Files Total (10 files)** | | **3,139** | **122** | **27** | `standard_only` | |

### Other Directory Contents

| Path | Contents |
|---|---|
| [`docs/DERIVATION.md`](../../../studies/coulomb-hk-vrep/evidence/docs/DERIVATION.md) | Self-contained mathematical derivation guide (Theorems 1–11B) and complete 114-theorem index |
| `studies/coulomb-hk-vrep/paper/` | Self-contained LaTeX manuscript [`paper/main.tex`](../../../studies/coulomb-hk-vrep/paper/main.tex) (1,512 lines); compiles locally to `paper/main.pdf` (60 pages) using the 9 vector PDF figures generated into `paper/figures/` by [`scripts/make_paper_figures.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/make_paper_figures.py) |
| `studies/coulomb-hk-vrep/evidence/docs/` | Companion `FormalChem-PDE` handoff specification (`evidence/docs/FORMALCHEM_PDE_HANDOFF_SPEC.md`) and detailed working proof notes |
| `studies/coulomb-hk-vrep/evidence/scripts/` | 12 pure-CPU numerical verification scripts (`exp1`–`exp12`, linked below), figure generator [`make_paper_figures.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/make_paper_figures.py), and log checker [`verify_all_logs.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/verify_all_logs.py) |
| `studies/coulomb-hk-vrep/evidence/logs/` | 12 machine-readable JSON outputs (`exp1`–`exp12`, linked below) corresponding 1-to-1 to the numerical verification scripts |

---

## Companion Manuscript, Figures, and Numerical Verification Index

### Manuscript and Figures (`paper/`)

- **Manuscript:** [`paper/main.tex`](../../../studies/coulomb-hk-vrep/paper/main.tex) (compiles locally to `paper/main.pdf` via Tectonic or `pdflatex`; PDFs are gitignored) — *Quantitative Hohenberg–Kohn inversion for three-dimensional Coulomb systems: an essential-spectrum theory of pure-state $v$-representability* (60 pages, 9 figures, full proofs of Theorems 1–11B, Lemmas 1.1–1.3, Lemmas 8D.A–8D.B, and Corollary 10A).
- **Vector Figures (`paper/figures/*.pdf`, generated locally from the JSON outputs in `logs/` by [`scripts/make_paper_figures.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/make_paper_figures.py)):**
  1. `fig1_weyl_band_and_blowup.pdf` — 3D torus Weyl essential spectrum band $[2\min\rho, 2\max\rho]$ and 14-order-of-magnitude $\min\rho \to 0$ inverse-norm blow-up (`exp1`).
  2. `fig2_interacting_3d_coulomb_and_my.pdf` — Interacting 3D Coulomb Full-CI stability on $\mathbb{T}^3$, nonlinear 3D Coulomb inversion, and $H^2_0$-Moreau–Yosida $O(\varepsilon)$ convergence (`exp1`, `exp5`, `exp7`).
  3. `fig3_open_r3_bakry_emery_collapse.pdf` — Open-$\mathbb{R}^3$ Bakry–Émery weighted spectrum collapse to $\{2\}$ vs. unweighted breakdown (`exp6`).
  4. `fig4_degeneracy_and_global_bregman_w2.pdf` — Three-fold $p$-shell $O(1/\Delta E)$ degeneracy breakdown and global Bregman / $W_2$ bounds (`exp2`, `exp7`).
  5. `fig5_nodal_and_global_vrep.pdf` — Closed-shell $1\sigma_g^2 1\sigma_u^2$ nodal-plane (H2) blow-up, Friedrichs lower coercivity, and global torus continuation (`exp8`).
  6. `fig6_interacting_global_and_r3.pdf` — Interacting torus canonical Gibbs thermal inversion ($D_\beta^{-1} \to v_*$), sixfold shell Gram spectrum, and unconditional open-$\mathbb{R}^3$ Theorem 4E bounds (`exp9`).
  7. `fig7_interacting_pure_vs_ensemble.pdf` — Six-site octahedron extended Hubbard splitting, 3D plane-wave $T_{1g} \to T_{2g}$ crossing ($\lambda_c = 0.099575$), and periodic heat-kernel scaling (`exp10`).
  8. `fig8_open_r3_global_vrep.pdf` — Open-$\mathbb{R}^3$ Zhislin-penalized vs. unpenalized Moreau–Yosida convergence, interacting He LPS gap, and Boys-function Gaussian Galerkin pure-vs-ensemble sweep (`exp11`).
  9. `fig9_stage7_carleman_and_open_vrep.pdf` — Unconditional Almgren sublevel scaling, nodal-plane unit-ball persistence ($2p_z \wedge 3p_z \wedge 4p_z$), and positive-branch Hydrogen DtN curves excluding $2s$ (`exp12`).

### Pure-CPU Numerical Verification Scripts (`scripts/` & `logs/`)

All 12 experiment scripts run strictly on CPU (`python3 -B`, zero GPU/Slurm):

| Script | Logged Output | Theorems Illustrated |
|---|---|---|
| [`exp1_3d_hk_fredholm_spectrum.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp1_3d_hk_fredholm_spectrum.py) | [`exp1_3d_hk_fredholm.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp1_3d_hk_fredholm.json) | 3D torus Weyl band $[2\min\rho, 2\max\rho]$, 3D point-nucleus Coulomb convergence, $\min\rho \to 0$ blow-up, nonlinear $H^2$ Newton inversion (Thms 1–2) |
| [`exp2_3d_degeneracy_non_pure_vrep.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp2_3d_degeneracy_non_pure_vrep.py) | [`exp2_3d_obstructions.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp2_3d_obstructions.json) | 3-fold $p$-shell $O(1/\Delta E)$ breakdown & finite Gaussian basis null-mode artifact |
| [`exp3_tddft_nonanalytic_switchon.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp3_tddft_nonanalytic_switchon.py) | [`exp3_tddft_nonanalytic.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp3_tddft_nonanalytic.json) | Non-time-analytic $e^{-c/t^2}$ continuum TDDFT Sturm–Liouville recovery & nodal-zero ellipticity collapse |
| [`exp4_lattice_nonanalytic_counterexample.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp4_lattice_nonanalytic_counterexample.py) | [`exp4_lattice_counterexample.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp4_lattice_counterexample.json) | Exact $C^\infty$ non-analytic 2-site lattice branching witness vs. continuum positivity barrier |
| [`exp5_interacting_3d_coulomb_hk.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp5_interacting_3d_coulomb_hk.py) | [`exp5_interacting_3d_coulomb.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp5_interacting_3d_coulomb.json) | Exact Full-CI interacting 2-electron spin-singlet 3D Coulomb Weyl band on $\mathbb{T}^3$ ($\lambda = 0, 1.0, 2.5$; Thms 1–2) |
| [`exp6_r3_weighted_hk.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp6_r3_weighted_hk.py) | [`exp6_r3_weighted_hk.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp6_r3_weighted_hk.json) | Open-$\mathbb{R}^3$ unweighted collapse vs. Bakry–Émery weighted spectrum and bounded-region inversion (Thms 4A–4B, 5A–5B) |
| [`exp7_bregman_w2_my.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp7_bregman_w2_my.py) | [`exp7_bregman_w2_my.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp7_bregman_w2_my.json) | Global Bregman, Wasserstein-$W_2$, $H^2_0$-Moreau–Yosida $O(\varepsilon)$ convergence, and Birman–Schwinger radius (Thms 6A–6D) |
| [`exp8_stage3_nodal_and_global.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp8_stage3_nodal_and_global.py) | [`exp8_stage3_nodal_and_global.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp8_stage3_nodal_and_global.json) | Diatomic $1\sigma_g^2 1\sigma_u^2$ nodal-plane counterexample to (H2), Friedrichs lower bound, full-space weighted nonlinear stability, and global torus continuation (Thms 4C–4D, 5C, 7A–7C) |
| [`exp9_stage4_interacting_global.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp9_stage4_interacting_global.py) | [`exp9_stage4_interacting_global.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp9_stage4_interacting_global.json) | Interacting 3D Coulomb canonical Gibbs inversion $D_\beta^{-1} \to v_*$, sixfold cosine shell Gram matrix, and unconditional radial He Theorem 4E bounds (Thms 4E, 8A–8C) |
| [`exp10_stage5_interacting_pure_vs_ensemble.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp10_stage5_interacting_pure_vs_ensemble.py) | [`exp10_stage5_interacting_pure_vs_ensemble.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp10_stage5_interacting_pure_vs_ensemble.json) | Six-site octahedron extended Hubbard exact diagonalization, 3D plane-wave $N=4$ $T_{1g}\to T_{2g}$ crossing, $N=3$ sixfold shell, and periodic heat-kernel scaling (Thm 8D, Lems 8D.A–8D.B) |
| [`exp11_stage6_open_r3_vrep.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp11_stage6_open_r3_vrep.py) | [`exp11_stage6_open_r3_vrep.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp11_stage6_open_r3_vrep.json) | Open-$\mathbb{R}^3$ Zhislin vs. unpenalized Moreau–Yosida, interacting He LPS gap, and Boys-function Gaussian Galerkin pure-vs-ensemble checks (Thms 9A–9C) |
| [`exp12_stage7_unconditional_carleman_and_open_vrep.py`](../../../studies/coulomb-hk-vrep/evidence/scripts/exp12_stage7_unconditional_carleman_and_open_vrep.py) | [`exp12_stage7_unconditional_carleman_and_open_vrep.json`](../../../studies/coulomb-hk-vrep/evidence/logs/exp12_stage7_unconditional_carleman_and_open_vrep.json) | Hydrogen $2p_z$ & triplet Almgren sublevel scaling, Theorem 6B nuclear-matched pairs, $2p_z\wedge 3p_z\wedge 4p_z$ unit-ball persistence, Coulomb-tail corridors, $l=1$ kernel & unregularized He regional inversion, and positive-branch Hydrogen DtN sweep (Thms 10A–11B, Cor 10A) |

---

## Independent Build, Axiom Verification, and Numerical Reproduction

### 1. Compile All 10 Lean 4 Modules and Audit Transitive Axioms

From the repository root (with `elan` selecting `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` cached via `lake exe cache get`):

```bash
set -euo pipefail
export LEAN_NUM_THREADS=2
python3 -B - <<'PYTHON'
import re, subprocess
from pathlib import Path

total = 0
for source in sorted(Path("Conjectures/CoulombHKVRep").glob("W4_5_*.lean")):
    mod = ".".join(source.with_suffix("").parts)
    text = source.read_text(encoding="utf-8")
    ns = re.search(r"^namespace (\S+)", text, re.M)[1]
    thms = re.findall(r"^(?:theorem|lemma)\s+(\S+)", text, re.M)
    subprocess.run(["lake", "--wfail", "build", "+" + mod], check=True)
    subprocess.run(["bash", "scripts/verify_axioms.sh", "--profile", "standard_only",
                    mod, *(f"{ns}.{t}" for t in thms)], check=True)
    total += len(thms)
print(f"ALL {total} PUBLIC THEOREMS VERIFIED.")
PYTHON
```

### 2. Pure-CPU Numerical Scripts, Figures, and Manuscript

All numerical scripts require Python 3 with `numpy`, `scipy`, and `matplotlib` (plus `mpmath` for `exp12`), and run strictly on CPU (single-threaded BLAS, zero GPU/Slurm):

```bash
# Run any individual experiment script (exp1 through exp12)
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 -B studies/coulomb-hk-vrep/evidence/scripts/exp12_stage7_unconditional_carleman_and_open_vrep.py

# Or run all 12 pure-CPU scripts in sequence (exp1 through exp12)
for i in $(seq 1 12); do
  for script in studies/coulomb-hk-vrep/evidence/scripts/exp${i}_*.py; do
    OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -B "$script"
  done
done

# Regenerate all 9 vector PDF figures into paper/figures/ from logs/
python3 -B studies/coulomb-hk-vrep/evidence/scripts/make_paper_figures.py

# Run the automated cross-check on the initial prototype logs (exp1-exp5)
python3 -B studies/coulomb-hk-vrep/evidence/scripts/verify_all_logs.py

# Rebuild the 60-page manuscript PDF (paper/main.pdf) from paper/main.tex
# Primary compiler used: Tectonic 0.15.0 (compatible with pdflatex)
tectonic studies/coulomb-hk-vrep/paper/main.tex
# Or using pdflatex:
# (cd studies/coulomb-hk-vrep/paper && pdflatex main.tex && pdflatex main.tex)
```

### 3. Companion `FormalChem-PDE` Build and Axiom Audit (Milestones 1–4, Release `v0.1.0-m4`)

The `FormalChem-PDE` repository (`Lean 4.36.0`, release `v0.1.0-m4`) is a separate companion repository and is **not part of this checkout**, so the commands below cannot be run and the claims cannot be verified here. In a separate checkout of `FormalChem-PDE`, the reported build and audit commands are:

```bash
# Fetch prebuilt Mathlib .olean cache and TauCeti R2 artifact cache mappings
lake exe cache get
LAKE_CONFIG=scripts/lake-cache.toml lake cache get --mappings-only \
  --service=tauceti-trusted --package=TauCeti --repo=TauCetiProject/TauCeti

# Build the library and dual-gate axiom/contract auditor, then run the audit
LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true lake build FormalChemPDE audit
LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true lake exe audit
```

---

## Attribution

This suite is an AI-assisted formalization and mathematical analysis conducted under the `FormalChem` verification standards (see [`AI-POLICY.md`](https://github.com/FormalChem/FormalChem/blob/main/docs/AI-POLICY.md)). Keqin Hu is the sole human author and assumes full academic responsibility for the work.

## License

Released under the [Apache-2.0](../../../LICENSE) license as part of `FormalChem`.
