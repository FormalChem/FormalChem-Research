<div align="center">

# FormalChem-Research

**Formalized chemistry research in Lean 4 — 21 self-contained studies, each pairing a compiled paper with machine-checked proofs, verification evidence, and a Chinese deep-dive guide.**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.19.0" src="https://img.shields.io/badge/chemlib-v0.19.0-6f42c1?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md)</sub>

</div>

---

## At a Glance

- **What this repository delivers:** 21 research studies under [`studies/`](studies/) — 444 pages of compiled manuscripts, 1,863 Lean 4 source files, standalone proof workspaces, and verification evidence — covering electronic structure, molecular geometry, reaction-network theory, statistical mechanics, thermodynamics, electrocatalysis, and mathematical chemistry.
- **How it fits the FormalChem stack:**

  | Repository | Role |
  |---|---|
  | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | Audited core library providing the official domain vocabulary and shared definitions. |
  | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | Open incubation platform where new chemistry is formalized on top of `chemlib`. |
  | **`FormalChem-Research`** (this repository) | Consolidated, citable archive of research studies, frontier conjecture developments, and comparator challenges. |

- **Verification standard:** every kernel-checked theorem has zero `sorry`, no custom axioms, and depends only on the standard axioms `{propext, Classical.choice, Quot.sound}`. Each study states its own trust boundary — what is proved in the Lean kernel, what is certified by exact-arithmetic replay, and what is proved analytically in the paper.

## Featured Highlights

- **2D Lennard–Jones Crystallization** — exact zero-gap crystallization for the two-dimensional untruncated (12,6) potential: periodic global uniqueness at $a^\star A_2$, finite-$N$ local crystallization, and a zero-oracle pure-kernel proof (33 modules, 1,488 theorems). [Study](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文解读](studies/lj2d-crystallization/README.zh-CN.md)
- **Perdew–Sun Exact Exchange** — unconditional kernel proof of $F_x < 1.174$ and $C/2^{1/3} < 0.867$ for all finite-rank, trace-class, and compact one-body density matrices: Stage 8 $D=512$ proves $C < 1.091839549855 < 1.091840$ ($F_x < 1.173357712963$, 3,585-module closure, 248,610 audited declarations), matching Ye Li's six-decimal rounded headline ($\le 1.091840$) while covering all compact positive contractions; `Stage8N2Sharp` proves the exact two-electron constant $C_2 = C_1 > 1.091817185$. [Study](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **3D Morse $M_8(3.0)$** — unconditional global optimality and uniqueness of the eight-particle three-dimensional Morse cluster at $\rho = 3$ (`Morse8.unique_unconditional`; 9,280 modules). [Study](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文解读](studies/morse8-global-optimality/README.zh-CN.md)
- **Refined BMV at $d = 3, m = 5$** — unconditional resolution for all orders $n \ge 1$ and the quintic continuum limit (5,100 modules, 42/42 boundary charts). [Study](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)

## Research Studies (21)

Grouped by the official [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) domain names. Verification scope: **Full Lean Kernel** = headline results kernel-verified; **Lean Kernel + Exact-Rational Replay** = Lean soundness kernel plus solver-free exact-rational certificates; **Lean Cert + Analytic Paper** = kernel-checked certificate layer with analytic proofs in the paper.

| Study · Paper · 中文 | Domain | Verification | Result |
|---|---|---|---|
| [`lj2d-crystallization`](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文](studies/lj2d-crystallization/README.zh-CN.md) | `MaterialsAndSolidState` | Full Lean Kernel | Exact zero-gap crystallization for the 2D untruncated Lennard–Jones (12,6) potential |
| [`lj2d-surface-energy`](studies/lj2d-surface-energy/) · [PDF](studies/lj2d-surface-energy/paper/main.pdf) · [中文](studies/lj2d-surface-energy/README.zh-CN.md) | `MaterialsAndSolidState` | Full Lean Kernel | Shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for triangular-lattice patches |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | `QuantumChemistry` | Full Lean Kernel | Global Perdew–Sun exact-exchange bounds $F_x < 1.174$ and $C/2^{1/3} < 0.867$ (Stage 8 $D=512$: $C < 1.091839549855$; $C_2 = C_1$) |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | `QuantumChemistry` | Lean Cert + Analytic Paper | Quantitative Hohenberg–Kohn inversion for 3D Coulomb systems |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | `QuantumChemistry` | Lean Cert + Analytic Paper | Müller lower-bound conjecture fails for physical spin $q = 2$ |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | `QuantumChemistry` | Full Lean Kernel | $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$ |
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | `QuantumChemistry` | Lean Cert + Analytic Paper | Beryllium ionization bound $N_c(4) \le 6$ |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | `QuantumChemistry` | Full Lean Kernel | Complete intersection classification of the CCD truncated cluster variety |
| [`ccsd-complete-intersection`](studies/ccsd-complete-intersection/) · [PDF](studies/ccsd-complete-intersection/paper/main.pdf) · [中文](studies/ccsd-complete-intersection/README.zh-CN.md) | `QuantumChemistry` | Full Lean Kernel | Complete intersection classification of the CCSD truncated cluster variety |
| [`morse8-global-optimality`](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文](studies/morse8-global-optimality/README.zh-CN.md) | `Structure` | Full Lean Kernel | Global optimality and uniqueness of the 3D eight-particle Morse cluster at $\rho = 3$ |
| [`lj2d-clusters-and-morse`](studies/lj2d-clusters-and-morse/) · [PDF](studies/lj2d-clusters-and-morse/paper/main.pdf) · [中文](studies/lj2d-clusters-and-morse/README.zh-CN.md) | `Structure` | Lean Kernel + Exact-Rational Replay | Global optimality and uniqueness of 2D Lennard–Jones clusters for $N = 5, 6, 7$ |
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | `Structure` | Lean Kernel + Exact-Rational Replay | Global optimality and uniqueness of the 3D eight-particle Lennard–Jones cluster |
| [`mohar-median-eigenvalues`](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文](studies/mohar-median-eigenvalues/README.zh-CN.md) | `Structure` | Full Lean Kernel | Resolution of Mohar's median eigenvalue conjecture and quantitative spectral gaps |
| [`lower-endotactic-persistence`](studies/lower-endotactic-persistence/) · [PDF](studies/lower-endotactic-persistence/paper/main.pdf) · [中文](studies/lower-endotactic-persistence/README.zh-CN.md) | `Kinetics` | Full Lean Kernel | Uniform persistence in arbitrary-dimension lower-endotactic reaction networks |
| [`enzyme-crnt`](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文](studies/enzyme-crnt/README.zh-CN.md) | `Kinetics` | Full Lean Kernel | Two open conjectures in enzymatic chemical reaction network theory resolved |
| [`catalysis-hopf-erk`](studies/catalysis-hopf-erk/) · [PDF](studies/catalysis-hopf-erk/paper/main.pdf) · [中文](studies/catalysis-hopf-erk/README.zh-CN.md) | `Kinetics` | Full Lean Kernel | Tristability and five positive steady states in the full ERK network |
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | `Electrochemistry` | Full Lean Kernel | Strict global kinetic–thermodynamic limits in multi-step electrocatalysis |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | `StatisticalMechanics` | Full Lean Kernel | Refined BMV lower-bound conjecture at $d = 3, m = 5$ for all $n \ge 1$ and the continuum limit |
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | `StatisticalMechanics` | Full Lean Kernel | Sharp thresholds and machine-checked verification of the Fancher–Horowitz response conjectures |
| [`phase-eq-nrtl`](studies/phase-eq-nrtl/) · [PDF](studies/phase-eq-nrtl/paper/main.pdf) · [中文](studies/phase-eq-nrtl/README.zh-CN.md) | `Thermodynamics` | Full Lean Kernel | Sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy |
| [`zz-unimodality-log-concavity`](studies/zz-unimodality-log-concavity/) · [PDF](studies/zz-unimodality-log-concavity/paper/main.pdf) · [中文](studies/zz-unimodality-log-concavity/README.zh-CN.md) | `OrganicAndInorganic` | Full Lean Kernel | Unbounded log-concavity failure and unconditional catacondensed unimodality for Clar polynomials |

## Quick Start

```bash
# 1. Read a study (landing page, compiled paper, Chinese deep-dive guide)
ls studies/ && cat studies/lj2d-crystallization/README.md

# 2. Verify one study (print the command first, then run it)
python3 -B scripts/verify.py perdew-sun-exact-exchange --dry-run
python3 -B scripts/verify.py lj2d-crystallization

# 3. Check repository integrity (no Lean invocation)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

`python3 -B scripts/verify.py --list` prints all 21 studies grouped by `chemlib` domain with their verification commands. See [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) for the five-minute walkthrough.

## Repository Layout & Documentation

```text
studies/    21 self-contained studies: paper/, README.md, README.zh-CN.md, evidence/, workspaces/
lean/       Lean 4 libraries: Papers/ (8 suites), ComparatorChallenges/ (8), Conjectures/
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md · AUDIT_ARCHIVE.md
registry/   studies.json · formalization.yaml · workspaces.json · statement_hashes.json
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh
vendor/     openai-math-persistence (Apache-2.0)
```

- **Documentation:** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`studies/README.md`](studies/README.md)
- **Complete catalog:** [`docs/CATALOG.md`](docs/CATALOG.md) — includes the 8 foundational `lean/Papers/` suites, the 8 `lean/ComparatorChallenges/` statement targets, and the hash-locked open target `SquareLatticeSAW`, all grouped by `chemlib` domain.
- **Statement lock & audit:** 19 audited statement files are pinned byte-for-byte in [`registry/statement_hashes.json`](registry/statement_hashes.json); the historical dual-blind semantic-audit record is preserved in [`docs/AUDIT_ARCHIVE.md`](docs/AUDIT_ARCHIVE.md).
- **Toolchain:** Lean `v4.36.0`, Mathlib `v4.36.0`, [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) `v0.19.0`, pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

## License and Citation

Code and manuscripts are released under the Apache-2.0 license ([`LICENSE`](LICENSE)); the vendored `vendor/openai-math-persistence/` proof base retains its upstream Apache-2.0 attribution. To cite this archive, reference the study's compiled paper under `studies/<slug>/paper/` together with the pinned commit of this repository.
