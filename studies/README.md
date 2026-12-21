# Research Studies (21)

Each directory under `studies/` is one self-contained research study: a compiled paper under
`paper/`, an English landing page (`README.md`), a Chinese deep-dive guide (`README.zh-CN.md`),
and — where applicable — its `workspaces/` and `evidence/`. Studies are tagged with the official
[`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) domain names.

| Domain | Studies |
|---|---:|
| `QuantumChemistry` | 7 |
| `MaterialsAndSolidState` | 2 |
| `Structure` | 4 |
| `Kinetics` | 3 |
| `Electrochemistry` | 1 |
| `StatisticalMechanics` | 2 |
| `Thermodynamics` | 1 |
| `OrganicAndInorganic` | 1 |

## By domain

### `QuantumChemistry` (7)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`be-ionization/`](be-ionization/) | [PDF](be-ionization/paper/main.pdf) | [中文](be-ionization/README.zh-CN.md) | Lean Cert + Analytic Paper | Beryllium ionization bound $N_c(4) \le 6$ |
| [`ccsd-complete-intersection/`](ccsd-complete-intersection/) | [PDF](ccsd-complete-intersection/paper/main.pdf) | [中文](ccsd-complete-intersection/README.zh-CN.md) | Full Lean Kernel | Complete intersection classification of the CCSD truncated cluster variety |
| [`coulomb-hk-vrep/`](coulomb-hk-vrep/) | [PDF](coulomb-hk-vrep/paper/main.pdf) | [中文](coulomb-hk-vrep/README.zh-CN.md) | Lean Cert + Analytic Paper | Quantitative Hohenberg-Kohn inversion for 3D Coulomb systems |
| [`coupled-cluster-ccd/`](coupled-cluster-ccd/) | [PDF](coupled-cluster-ccd/paper/main.pdf) | [中文](coupled-cluster-ccd/README.zh-CN.md) | Full Lean Kernel | Complete intersection classification of the CCD truncated cluster variety |
| [`muller-q2-atomic/`](muller-q2-atomic/) | [PDF](muller-q2-atomic/paper/main.pdf) | [中文](muller-q2-atomic/README.zh-CN.md) | Lean Cert + Analytic Paper | Müller lower-bound conjecture fails for physical spin $q=2$ |
| [`perdew-sun-exact-exchange/`](perdew-sun-exact-exchange/) | [PDF](perdew-sun-exact-exchange/paper/main.pdf) | [中文](perdew-sun-exact-exchange/README.zh-CN.md) | Full Lean Kernel | Global Perdew-Sun exact-exchange bounds $F_x < 1.174$ and $C/2^{1/3} < 0.867$ (Stage 8 $D=512$: $C < 1.091839549855 < 1.091840$; $C_2 = C_1$) |
| [`universal-ionization-67/`](universal-ionization-67/) | [PDF](universal-ionization-67/paper/main.pdf) | [中文](universal-ionization-67/README.zh-CN.md) | Full Lean Kernel | $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$ |

### `MaterialsAndSolidState` (2)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`lj2d-crystallization/`](lj2d-crystallization/) | [PDF](lj2d-crystallization/paper/main.pdf) | [中文](lj2d-crystallization/README.zh-CN.md) | Full Lean Kernel | Exact zero-gap crystallization for the 2D untruncated Lennard-Jones (12,6) potential |
| [`lj2d-surface-energy/`](lj2d-surface-energy/) | [PDF](lj2d-surface-energy/paper/main.pdf) | [中文](lj2d-surface-energy/README.zh-CN.md) | Full Lean Kernel | Shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for triangular-lattice patches |

### `Structure` (4)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`lj2d-clusters-and-morse/`](lj2d-clusters-and-morse/) | [PDF](lj2d-clusters-and-morse/paper/main.pdf) | [中文](lj2d-clusters-and-morse/README.zh-CN.md) | Lean Kernel + Exact-Rational Replay | Global optimality and uniqueness of 2D Lennard-Jones clusters for $N = 5, 6, 7$ |
| [`lj8-global-optimality/`](lj8-global-optimality/) | [PDF](lj8-global-optimality/paper/main.pdf) | [中文](lj8-global-optimality/README.zh-CN.md) | Lean Kernel + Exact-Rational Replay | Global optimality and uniqueness of the 3D eight-particle Lennard-Jones cluster |
| [`mohar-median-eigenvalues/`](mohar-median-eigenvalues/) | [PDF](mohar-median-eigenvalues/paper/main.pdf) | [中文](mohar-median-eigenvalues/README.zh-CN.md) | Full Lean Kernel | Resolution of Mohar's median eigenvalue conjecture and quantitative spectral gaps |
| [`morse8-global-optimality/`](morse8-global-optimality/) | [PDF](morse8-global-optimality/paper/main.pdf) | [中文](morse8-global-optimality/README.zh-CN.md) | Full Lean Kernel | Global optimality and uniqueness of the 3D eight-particle Morse cluster at $\rho = 3$ |

### `Kinetics` (3)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`catalysis-hopf-erk/`](catalysis-hopf-erk/) | [PDF](catalysis-hopf-erk/paper/main.pdf) | [中文](catalysis-hopf-erk/README.zh-CN.md) | Full Lean Kernel | Tristability and five positive steady states in the full ERK network |
| [`enzyme-crnt/`](enzyme-crnt/) | [PDF](enzyme-crnt/paper/main.pdf) | [中文](enzyme-crnt/README.zh-CN.md) | Full Lean Kernel | Two open conjectures in enzymatic chemical reaction network theory resolved |
| [`lower-endotactic-persistence/`](lower-endotactic-persistence/) | [PDF](lower-endotactic-persistence/paper/main.pdf) | [中文](lower-endotactic-persistence/README.zh-CN.md) | Full Lean Kernel | Uniform persistence in arbitrary-dimension lower-endotactic reaction networks |

### `Electrochemistry` (1)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`electrocatalysis-limits/`](electrocatalysis-limits/) | [PDF](electrocatalysis-limits/paper/main.pdf) | [中文](electrocatalysis-limits/README.zh-CN.md) | Full Lean Kernel | Strict global kinetic-thermodynamic limits in multi-step electrocatalysis |

### `StatisticalMechanics` (2)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`fancher-horowitz-tur/`](fancher-horowitz-tur/) | [PDF](fancher-horowitz-tur/paper/main.pdf) | [中文](fancher-horowitz-tur/README.zh-CN.md) | Full Lean Kernel | Sharp thresholds and machine-checked verification of the Fancher-Horowitz response conjectures |
| [`refined-bmv-d3-m5/`](refined-bmv-d3-m5/) | [PDF](refined-bmv-d3-m5/paper/main.pdf) | [中文](refined-bmv-d3-m5/README.zh-CN.md) | Full Lean Kernel | Refined BMV lower-bound conjecture at $d=3, m=5$ for all $n \ge 1$ and the continuum limit |

### `Thermodynamics` (1)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`phase-eq-nrtl/`](phase-eq-nrtl/) | [PDF](phase-eq-nrtl/paper/main.pdf) | [中文](phase-eq-nrtl/README.zh-CN.md) | Full Lean Kernel | Sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy |

### `OrganicAndInorganic` (1)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`zz-unimodality-log-concavity/`](zz-unimodality-log-concavity/) | [PDF](zz-unimodality-log-concavity/paper/main.pdf) | [中文](zz-unimodality-log-concavity/README.zh-CN.md) | Full Lean Kernel | Unbounded log-concavity failure and unconditional catacondensed unimodality for Clar polynomials |

## Notes

- Verification commands for every study: `python3 -B scripts/verify.py --list`.
- Complete catalog including the 8 foundational `lean/Papers/` suites and the 8
  `lean/ComparatorChallenges/`: [`docs/CATALOG.md`](../docs/CATALOG.md).
- Repository layout and build boundaries: [`docs/ARCHITECTURE.md`](../docs/ARCHITECTURE.md).
