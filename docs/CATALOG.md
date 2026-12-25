# Unified Catalog

This catalog lists every formalized result in FormalChem-Research, grouped strictly by the
official [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) domain names:

| Domain | Frontier studies | `lean/Papers/` suites | `lean/ComparatorChallenges/` | Open targets |
|---|---:|---:|---:|---:|
| `QuantumChemistry` | 7 | 0 | 1 | 0 |
| `MaterialsAndSolidState` | 2 | 0 | 0 | 0 |
| `Structure` | 5 | 0 | 1 | 0 |
| `Kinetics` | 3 | 3 | 2 | 0 |
| `Electrochemistry` | 4 | 2 | 1 | 0 |
| `StatisticalMechanics` | 3 | 0 | 1 | 0 |
| `Thermodynamics` | 1 | 0 | 1 | 0 |
| `OrganicAndInorganic` | 1 | 0 | 0 | 0 |
| `SurfaceAndCatalysis` | 0 | 3 | 0 | 0 |
| `PolymerAndSoftMatter` | 0 | 0 | 1 | 1 |

---

## 1. Frontier research studies (`studies/`, 26)

Each study bundles a compiled paper (`paper/`, on the unified `templates/formalchem-paper.sty`
template), an English landing page (`README.md`), a Chinese deep-dive guide (`README.zh-CN.md`),
and its `workspaces/`, `evidence/`, and study-scoped `tools/` where present. The 26 papers total
**633 compiled pages**; the `studies/` tree holds 772 tracked files / 43.7 MB (Git tracked blob size).
Run `python3 -B scripts/verify.py --list` for per-study verification commands.

### `QuantumChemistry` (7)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`be-ionization/`](../studies/be-ionization/) | [PDF](../studies/be-ionization/paper/main.pdf) | [中文](../studies/be-ionization/README.zh-CN.md) | Lean Cert + Analytic Paper | Beryllium ionization bound $N_c(4) \le 6$ |
| [`ccsd-complete-intersection/`](../studies/ccsd-complete-intersection/) | [PDF](../studies/ccsd-complete-intersection/paper/main.pdf) | [中文](../studies/ccsd-complete-intersection/README.zh-CN.md) | Full Lean Kernel | Complete intersection classification of the CCSD truncated cluster variety |
| [`coulomb-hk-vrep/`](../studies/coulomb-hk-vrep/) | [PDF](../studies/coulomb-hk-vrep/paper/main.pdf) | [中文](../studies/coulomb-hk-vrep/README.zh-CN.md) | Lean Cert + Analytic Paper | Quantitative Hohenberg-Kohn inversion for 3D Coulomb systems |
| [`coupled-cluster-ccd/`](../studies/coupled-cluster-ccd/) | [PDF](../studies/coupled-cluster-ccd/paper/main.pdf) | [中文](../studies/coupled-cluster-ccd/README.zh-CN.md) | Full Lean Kernel | Complete intersection classification of the CCD truncated cluster variety |
| [`muller-q2-atomic/`](../studies/muller-q2-atomic/) | [PDF](../studies/muller-q2-atomic/paper/main.pdf) | [中文](../studies/muller-q2-atomic/README.zh-CN.md) | Lean Cert + Analytic Paper | Müller lower-bound conjecture fails for physical spin $q=2$ |
| [`perdew-sun-exact-exchange/`](../studies/perdew-sun-exact-exchange/) | [PDF](../studies/perdew-sun-exact-exchange/paper/main.pdf) | [中文](../studies/perdew-sun-exact-exchange/README.zh-CN.md) | Full Lean Kernel | Global Perdew-Sun exact-exchange bounds $F_x < 1.174$ and $C/2^{1/3} < 0.867$ (Stage 8 $D=512$: $C < 1.091839549855 < 1.091840$; $C_2 = C_1$; compact case via spectral representation in extended-real form) |
| [`universal-ionization-67/`](../studies/universal-ionization-67/) | [PDF](../studies/universal-ionization-67/paper/main.pdf) | [中文](../studies/universal-ionization-67/README.zh-CN.md) | Full Lean Kernel | $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$ |

### `MaterialsAndSolidState` (2)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`lj2d-crystallization/`](../studies/lj2d-crystallization/) | [PDF](../studies/lj2d-crystallization/paper/main.pdf) | [中文](../studies/lj2d-crystallization/README.zh-CN.md) | Full Lean Kernel | Exact zero-gap crystallization for the 2D untruncated Lennard-Jones (12,6) potential |
| [`lj2d-surface-energy/`](../studies/lj2d-surface-energy/) | [PDF](../studies/lj2d-surface-energy/paper/main.pdf) | [中文](../studies/lj2d-surface-energy/README.zh-CN.md) | Full Lean Kernel | Shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for triangular-lattice patches |

### `Structure` (5)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`lj2d-clusters-and-morse/`](../studies/lj2d-clusters-and-morse/) | [PDF](../studies/lj2d-clusters-and-morse/paper/main.pdf) | [中文](../studies/lj2d-clusters-and-morse/README.zh-CN.md) | Full Lean Kernel | Unconditional 100% pure Lean 4 global optimality and uniqueness of 2D Lennard-Jones clusters for $N = 4, 5, 6, 7$ |
| [`lj8-global-optimality/`](../studies/lj8-global-optimality/) | [PDF](../studies/lj8-global-optimality/paper/main.pdf) | [中文](../studies/lj8-global-optimality/README.zh-CN.md) | Full Lean Kernel | Unconditional 100% pure Lean 4 global optimality and $E(3) \times S_8$ uniqueness of the 3D eight-particle Lennard-Jones cluster ($C_s$ capped pentagonal bipyramid; energy interval width $2 \times 10^{-48}$; 208 in-tree modules / 140,826 lines; Zenodo `10.5281/zenodo.25583006` retained for independent Python cross-check) |
| [`lj9-global-optimality/`](../studies/lj9-global-optimality/) | [PDF](../studies/lj9-global-optimality/paper/main.pdf) | [中文](../studies/lj9-global-optimality/README.zh-CN.md) | Lean Kernel + Exact-Rational Replay | Exact global optimality and $E(3) \times S_9$ uniqueness of the 3D nine-particle Lennard-Jones cluster ($C_{2v}$ tricapped trigonal prism; energy width $795/2^{157}$ around $-24.11336043364718\ldots$; Lean 4.36.0 6 modules / 782 lines / 38 public theorems; five-layer Python replay archive Zenodo DOI `10.5281/zenodo.25597237`; $L_5, L_6, L_7$ unconditional in pure Lean, sole upstream premise $L_8 \ge -19821489193/10^9$ from companion 3D LJ8, Zenodo DOI `10.5281/zenodo.25583006`) |
| [`mohar-median-eigenvalues/`](../studies/mohar-median-eigenvalues/) | [PDF](../studies/mohar-median-eigenvalues/paper/main.pdf) | [中文](../studies/mohar-median-eigenvalues/README.zh-CN.md) | Full Lean Kernel | Resolution of Mohar's median eigenvalue conjecture and quantitative spectral gaps |
| [`morse8-global-optimality/`](../studies/morse8-global-optimality/) | [PDF](../studies/morse8-global-optimality/paper/main.pdf) | [中文](../studies/morse8-global-optimality/README.zh-CN.md) | Full Lean Kernel | Global optimality and uniqueness of the 3D eight-particle Morse cluster at $\rho = 3$ |

### `Kinetics` (3)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`catalysis-hopf-erk/`](../studies/catalysis-hopf-erk/) | [PDF](../studies/catalysis-hopf-erk/paper/main.pdf) | [中文](../studies/catalysis-hopf-erk/README.zh-CN.md) | Full Lean Kernel | Tristability and five positive steady states in the full ERK network: disproof of Conjecture 5.10 with sharp spectral/Hurwitz certificates |
| [`enzyme-crnt/`](../studies/enzyme-crnt/) | [PDF](../studies/enzyme-crnt/paper/main.pdf) | [中文](../studies/enzyme-crnt/README.zh-CN.md) | Full Lean Kernel | Two open conjectures in enzymatic chemical reaction network theory resolved |
| [`lower-endotactic-persistence/`](../studies/lower-endotactic-persistence/) | [PDF](../studies/lower-endotactic-persistence/paper/main.pdf) | [中文](../studies/lower-endotactic-persistence/README.zh-CN.md) | Full Lean Kernel | Uniform persistence in arbitrary-dimension lower-endotactic reaction networks |

### `Electrochemistry` (4)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`electrocatalysis-limits/`](../studies/electrocatalysis-limits/) | [PDF](../studies/electrocatalysis-limits/paper/main.pdf) | [中文](../studies/electrocatalysis-limits/README.zh-CN.md) | Full Lean Kernel | Strict global kinetic-thermodynamic limits in multi-step electrocatalysis |
| [`dynamic-electrocatalysis/`](../studies/dynamic-electrocatalysis/) | [PDF](../studies/dynamic-electrocatalysis/paper/main.pdf) | [中文](../studies/dynamic-electrocatalysis/README.zh-CN.md) | Full Lean Kernel | Strict limits and design rules for pulsed electrocatalysis: machine-checked envelope theory from pure-potential no-go to capacitive frequency cutoffs, with a continuous periodic-orbit bridge and general $n_i\ge0$ ceilings |
| [`mlip-mechanism-faithfulness/`](../studies/mlip-mechanism-faithfulness/) | [PDF](../studies/mlip-mechanism-faithfulness/paper/main.pdf) | [中文](../studies/mlip-mechanism-faithfulness/README.zh-CN.md) | Full Lean Kernel | Machine-checked transfer bounds for MLIP potential-surface errors, saddle persistence, OER/HER ranking, and physical degree of rate control |
| [`mechanism-falsification/`](../studies/mechanism-falsification/) | [PDF](../studies/mechanism-falsification/paper/main.pdf) | [中文](../studies/mechanism-falsification/README.zh-CN.md) | Full Lean Kernel | Parameter-free falsification of electrocatalytic mechanisms from macroscopic polarization curves: smooth boundary-layer curvature, end-to-end two-step Frumkin deriv, and general-$n$ selectivity boxes |

### `StatisticalMechanics` (3)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`fancher-horowitz-conjecture-c/`](../studies/fancher-horowitz-conjecture-c/) | [PDF](../studies/fancher-horowitz-conjecture-c/paper/main.pdf) | [中文](../studies/fancher-horowitz-conjecture-c/README.zh-CN.md) | Full Lean Kernel | Circulation minimax duality, all-$N$ binary cuts, and the complete five-state solution of the Fancher-Horowitz Conjecture C (66 new modules / 15,814 lines / 544 public theorems; external six-state exact-arithmetic evidence reported separately outside the Lean kernel) |
| [`fancher-horowitz-tur/`](../studies/fancher-horowitz-tur/) | [PDF](../studies/fancher-horowitz-tur/paper/main.pdf) | [中文](../studies/fancher-horowitz-tur/README.zh-CN.md) | Full Lean Kernel | Sharp thresholds and machine-checked verification of the Fancher-Horowitz response conjectures |
| [`refined-bmv-d3-m5/`](../studies/refined-bmv-d3-m5/) | [PDF](../studies/refined-bmv-d3-m5/paper/main.pdf) | [中文](../studies/refined-bmv-d3-m5/README.zh-CN.md) | Full Lean Kernel | Refined BMV lower-bound conjecture at $d=3, m=5$ for all $n \ge 1$ and the continuum limit |

### `Thermodynamics` (1)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`phase-eq-nrtl/`](../studies/phase-eq-nrtl/) | [PDF](../studies/phase-eq-nrtl/paper/main.pdf) | [中文](../studies/phase-eq-nrtl/README.zh-CN.md) | Full Lean Kernel | Sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy, with a kernel-verified closed-form criterion in tabulated parameters |

### `OrganicAndInorganic` (1)

| Study | Paper | 中文解读 | Verification | Result |
|---|---|---|---|---|
| [`zz-unimodality-log-concavity/`](../studies/zz-unimodality-log-concavity/) | [PDF](../studies/zz-unimodality-log-concavity/paper/main.pdf) | [中文](../studies/zz-unimodality-log-concavity/README.zh-CN.md) | Full Lean Kernel | Unbounded log-concavity failure and unconditional catacondensed unimodality for Clar polynomials |

---

## 2. Foundational paper suites (`lean/Papers/`, 8)

Per-paper, zero-`sorry` formalizations compiled through the root `lakefile.toml` (`Papers.*` library).

| Domain | Suite | Topic | Status | Registry ID |
|---|---|---|---|---|
| `Kinetics` | [`ComplexBalancedGAC/`](../lean/Papers/ComplexBalancedGAC/) | Complex-Balanced Global Attractor Conjecture | `proved` | `M1-B2` |
| `Kinetics` | [`DeficiencyTheory/`](../lean/Papers/DeficiencyTheory/) | Feinberg Deficiency Zero and Deficiency One Theorems | `proved` | `M1-B1` |
| `Kinetics` | [`NonIdealCRNT/`](../lean/Papers/NonIdealCRNT/) | Generalized Horn-Jackson dissipation and uniqueness for non-ideal complex-balanced networks | `proved` | `M4-A5` |
| `Electrochemistry` | [`ElectrocatalysisHER_OER/`](../lean/Papers/ElectrocatalysisHER_OER/) | Non-equilibrium global convergence and monotonicity of HER/OER electrocatalytic microkinetics | `proved` | `M1-A1` |
| `Electrochemistry` | [`ElectrocatalysisScalingWall/`](../lean/Papers/ElectrocatalysisScalingWall/) | Universal scaling wall for four-electron OER/ORR and its exact breaking criterion | `proved` | `M4-A4` |
| `SurfaceAndCatalysis` | [`FrumkinMultistationarity/`](../lean/Papers/FrumkinMultistationarity/) | Global stability and multistationarity thresholds for Frumkin/Temkin lateral-interaction surface networks | `proved` | `M1-A2` |
| `SurfaceAndCatalysis` | [`NH3SynthesisDeepTheory/`](../lean/Papers/NH3SynthesisDeepTheory/) | Ammonia synthesis deep theory | `proved` | `M4-A7` |
| `SurfaceAndCatalysis` | [`NH3SynthesisMechanisms/`](../lean/Papers/NH3SynthesisMechanisms/) | Ammonia synthesis mechanisms | `proved` | `M4-A6` |

---

## 3. Classical comparator challenges (`lean/ComparatorChallenges/`, 8)

Minimal-import statement targets; see [`lean/ComparatorChallenges/README.md`](../lean/ComparatorChallenges/README.md).

| Domain | Challenge | Statement | Status |
|---|---|---|---|
| `QuantumChemistry` | [`BrillouinStationarity.lean`](../lean/ComparatorChallenges/BrillouinStationarity.lean) | Orthogonal-basis Brillouin / Fock projector stationarity theorem | `statement_audited` |
| `Structure` | [`CoulsonRushbrooke.lean`](../lean/ComparatorChallenges/CoulsonRushbrooke.lean) | Coulson-Rushbrooke alternant hydrocarbon pairing theorem | `statement_audited` |
| `Kinetics` | [`ComplexBalancedGAC.lean`](../lean/ComparatorChallenges/ComplexBalancedGAC.lean) | Independent complex-balanced global attractor interface | `proved` |
| `Kinetics` | [`GaleNikaidoInjectivity.lean`](../lean/ComparatorChallenges/GaleNikaidoInjectivity.lean) | Gale-Nikaido P-matrix global injectivity for mass-action reaction networks | `statement_audited` |
| `Electrochemistry` | [`NernstPlanckEquilibrium.lean`](../lean/ComparatorChallenges/NernstPlanckEquilibrium.lean) | One-dimensional single-species zero-flux Nernst-Planck equilibrium | `statement_audited` |
| `StatisticalMechanics` | [`OneDIsingCorrelation.lean`](../lean/ComparatorChallenges/OneDIsingCorrelation.lean) | Exact two-point correlation decay of the finite open-boundary 1D Ising chain | `statement_audited` |
| `Thermodynamics` | [`OnsagerReciprocity.lean`](../lean/ComparatorChallenges/OnsagerReciprocity.lean) | Onsager reciprocal relations for detailed-balanced mass-action networks | `statement_audited` |
| `PolymerAndSoftMatter` | [`FloryHugginsSpinodal.lean`](../lean/ComparatorChallenges/FloryHugginsSpinodal.lean) | Multi-component Flory-Huggins spinodal stability criterion | `statement_audited` |

---

## 4. Open targets

| Domain | Target | Status | Notes |
|---|---|---|---|
| `PolymerAndSoftMatter` | [`SquareLatticeSAW.lean`](../lean/Conjectures/SquareLatticeSAW.lean) | `statement_audited` | Nienhuis strong asymptotic scaling conjecture for 2D square-lattice self-avoiding walks; hash-locked open target (`pending_proof`). |
| `Kinetics` | [`ComplexBalancedGAC.lean`](../lean/Conjectures/ComplexBalancedGAC.lean) | `proved` | Conjecture-track entry discharged through [`lean/Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../lean/Papers/ComplexBalancedGAC/ComparatorAdapter.lean). |

---

## Registries and verification

- Machine-readable study catalog: [`registry/studies.json`](../registry/studies.json).
- Formalization catalog (31 entries): [`registry/formalization.yaml`](../registry/formalization.yaml).
- Workspace and verifier inventory: [`registry/workspaces.json`](../registry/workspaces.json).
- Statement-lock digests (19 files): [`registry/statement_hashes.json`](../registry/statement_hashes.json).
- Repository checks: `python3 -B scripts/check_statement_hashes.py` and `python3 -B scripts/check_repo.py --skip-axioms`. The latter runs the v3 paper checks by default (26/26 `paper/formalchem-paper.sty` copies byte-identical to `templates/formalchem-paper.sty`, and 26/26 `paper/main.pdf` files with non-empty `Title` and a `FormalChem Collaboration` `Author` in `pdfinfo` metadata); `--require-v3-papers` is a compatibility no-op and `--skip-v3-papers` skips the check for debugging.
- Publication standard: [`templates/README.md`](../templates/README.md) documents `templates/formalchem-paper.sty` and `templates/formalchem_figstyle.py`. Supporting Python tools live under `studies/<slug>/tools/` (`dynamic-electrocatalysis`, `fancher-horowitz-tur`, `mechanism-falsification`, `mlip-mechanism-faithfulness`); there is no top-level `tools/` directory.
- Immutable archive tags: `v1.0-chemlib-v0.5.0-archive` (historical pre-`chemlib@v0.9.0` snapshot); `v2.0-pre-cleanup-archive` (complete pre-cleanup tree, including superseded exploratory workspaces and `paper_archive/` drafts; recover any path with `git checkout v2.0-pre-cleanup-archive -- <path>`); and `v3.0-pre-overhaul-archive` (`cf85a86c`, pre-slim-down v3.0 tree preserving three archived heavy directories with sibling `.ARCHIVE.md` pointers: `studies/morse8-global-optimality/evidence/morse8_data/orbits/`, `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/`, and `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/`; restore with `git checkout v3.0-pre-overhaul-archive -- <path> && git restore --staged <path>`).
