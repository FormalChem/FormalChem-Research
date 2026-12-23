<div align="center">

# FormalChem-Research

**Machine-checked chemistry in Lean 4 — 23 self-contained studies, each pairing a compiled paper with kernel-verified proofs, verification evidence, and a Chinese deep-dive guide.**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.20.0" src="https://img.shields.io/badge/chemlib-v0.20.0-6f42c1?style=flat-square">
  <img alt="License Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<p>
  <a href="https://formalchem.github.io">Portal</a> ·
  <a href="#featured-highlights">Highlights</a> ·
  <a href="#research-studies-23">Studies (23)</a> ·
  <a href="#quick-start">Quick Start</a> ·
  <a href="docs/CATALOG.md">Catalog</a> ·
  <a href="#citation">Citation</a>
</p>

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md)</sub>

</div>

---

## At a Glance

- **23 self-contained studies** under [`studies/`](studies/) — **514 compiled paper pages**, a Chinese deep-dive guide for every study, and **10,550 in-house Lean 4 files**: **1,536** in the root [`lean/`](lean/) Lake libraries (`Papers` 66, `ComparatorChallenges` 8, `Conjectures` 1,462) and **9,014** in bundled study workspaces and evidence, plus **71** vendored `GACPersistence` modules (**1,607 root Lake modules** in total).
- **Verification standard:** every kernel-checked theorem has zero `sorry`, no custom axioms, and depends only on `{propext, Classical.choice, Quot.sound}`. Each study states its own trust boundary — what is proved in the Lean kernel, what is certified by exact-arithmetic replay, and what is proved analytically in the paper. Nineteen audited statement files are byte-locked in [`registry/statement_hashes.json`](registry/statement_hashes.json).

| Repository | Role |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | Audited core library providing the official chemistry domain vocabulary and shared definitions. |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | Open incubation platform for new chemistry formalized on top of `chemlib`. |
| **`FormalChem-Research`** (this repository) | Consolidated, citable archive of research studies, frontier conjecture developments, and comparator challenges. |
| [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) | Continuum PDE counterpart formalizing analytic layers that complement the discrete formalizations. |
| [`formalchem.github.io`](https://formalchem.github.io) | Public research portal and browsable catalog. |

## Featured Highlights

- **Two-Dimensional Lennard–Jones Crystallization** — exact zero-gap crystallization for the two-dimensional untruncated (12,6) potential: periodic global uniqueness at the triangular lattice $a^\star A_2$, finite-$N$ local crystallization, and a zero-oracle proof checked entirely in the Lean kernel. [Study](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文解读](studies/lj2d-crystallization/README.zh-CN.md)
- **Perdew–Sun Exact Exchange** — unconditional kernel proof of the global Perdew–Sun exact-exchange bounds for all finite-rank, trace-class, and compact one-body density matrices: $C < 1.09183955 < 1.091840$, $C/2^{1/3} < 0.867$, and $F_x < 1.17335772 < 1.174$, together with the exact two-electron constant $C_2 = C_1 > 1.091817185$. [Study](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **Three-Dimensional Morse $M_8(3.0)$** — unconditional global optimality and uniqueness of the eight-particle Morse cluster at $\rho = 3$: the unique global minimizer modulo $\mathrm{E}(3)\times S_8$ is the $D_{2d}$ snub disphenoid. [Study](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文解读](studies/morse8-global-optimality/README.zh-CN.md)
- **Refined Bessis–Moussa–Villani Conjecture at $d = 3, m = 5$** — unconditional resolution of the refined lower-bound conjecture for every order $n \ge 1$, together with the quintic continuum limit. [Study](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)

## Research Studies (23)

Grouped by the official [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) domain names. Verification scope: **Full Lean Kernel** = headline results kernel-verified; **Lean Kernel + Exact-Rational Replay** = Lean soundness kernel plus solver-free exact-rational certificates; **Lean Cert + Analytic Paper** = kernel-checked certificate layer with analytic proofs in the paper.

### QuantumChemistry (7)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | Lean Cert + Analytic Paper | Beryllium ionization bound $N_c(4) \le 6$ |
| [`ccsd-complete-intersection`](studies/ccsd-complete-intersection/) · [PDF](studies/ccsd-complete-intersection/paper/main.pdf) · [中文](studies/ccsd-complete-intersection/README.zh-CN.md) | Full Lean Kernel | Complete intersection classification of the CCSD truncated cluster variety |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | Lean Cert + Analytic Paper | Quantitative Hohenberg–Kohn inversion for 3D Coulomb systems |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | Full Lean Kernel | Complete intersection classification of the CCD truncated cluster variety |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | Lean Cert + Analytic Paper | Müller lower-bound conjecture fails for physical spin $q = 2$ |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | Full Lean Kernel | Global Perdew–Sun exact-exchange bounds $C < 1.09183955 < 1.091840$, $F_x < 1.17335772 < 1.174$, and $C_2 = C_1 > 1.091817185$ |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | Full Lean Kernel | $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$ |

### Structure (4)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`lj2d-clusters-and-morse`](studies/lj2d-clusters-and-morse/) · [PDF](studies/lj2d-clusters-and-morse/paper/main.pdf) · [中文](studies/lj2d-clusters-and-morse/README.zh-CN.md) | Lean Kernel + Exact-Rational Replay | Global optimality and uniqueness of 2D Lennard–Jones clusters for $N = 5, 6, 7$ |
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | Lean Kernel + Exact-Rational Replay | Global optimality and uniqueness of the 3D eight-particle Lennard–Jones cluster |
| [`mohar-median-eigenvalues`](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文](studies/mohar-median-eigenvalues/README.zh-CN.md) | Full Lean Kernel | Resolution of Mohar's median eigenvalue conjecture and quantitative spectral gaps |
| [`morse8-global-optimality`](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文](studies/morse8-global-optimality/README.zh-CN.md) | Full Lean Kernel | Global optimality and uniqueness of the 3D eight-particle Morse cluster at $\rho = 3$ |

### Kinetics (3)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`catalysis-hopf-erk`](studies/catalysis-hopf-erk/) · [PDF](studies/catalysis-hopf-erk/paper/main.pdf) · [中文](studies/catalysis-hopf-erk/README.zh-CN.md) | Full Lean Kernel | Tristability and five positive steady states in the full ERK network: disproof of Conjecture 5.10 with sharp spectral/Hurwitz certificates |
| [`enzyme-crnt`](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文](studies/enzyme-crnt/README.zh-CN.md) | Full Lean Kernel | Two open conjectures in enzymatic chemical reaction network theory resolved |
| [`lower-endotactic-persistence`](studies/lower-endotactic-persistence/) · [PDF](studies/lower-endotactic-persistence/paper/main.pdf) · [中文](studies/lower-endotactic-persistence/README.zh-CN.md) | Full Lean Kernel | Uniform persistence of bounded trajectories in arbitrary-dimension lower-endotactic reaction networks |

### MaterialsAndSolidState (2)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`lj2d-crystallization`](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文](studies/lj2d-crystallization/README.zh-CN.md) | Full Lean Kernel | Exact zero-gap crystallization for the 2D untruncated Lennard–Jones (12,6) potential |
| [`lj2d-surface-energy`](studies/lj2d-surface-energy/) · [PDF](studies/lj2d-surface-energy/paper/main.pdf) · [中文](studies/lj2d-surface-energy/README.zh-CN.md) | Full Lean Kernel | Shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for triangular-lattice patches |

### StatisticalMechanics (2)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | Full Lean Kernel | Sharp thresholds and machine-checked verification of the Fancher–Horowitz response conjectures |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | Full Lean Kernel | Refined BMV lower-bound conjecture at $d = 3, m = 5$ for all $n \ge 1$ and the continuum limit |

### Electrochemistry (3)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | Full Lean Kernel | Strict global kinetic–thermodynamic limits in multi-step electrocatalysis |
| [`dynamic-electrocatalysis`](studies/dynamic-electrocatalysis/) · [PDF](studies/dynamic-electrocatalysis/paper/main.pdf) · [中文](studies/dynamic-electrocatalysis/README.zh-CN.md) | Full Lean Kernel | Strict limits and design rules for pulsed electrocatalysis: machine-checked envelope theory from pure-potential no-go to capacitive frequency cutoffs, with a continuous periodic-orbit bridge and general $n_i\ge0$ ceilings |
| [`mechanism-falsification`](studies/mechanism-falsification/) · [PDF](studies/mechanism-falsification/paper/main.pdf) · [中文](studies/mechanism-falsification/README.zh-CN.md) | Full Lean Kernel | Parameter-free falsification of electrocatalytic mechanisms from macroscopic polarization curves: smooth boundary-layer curvature, end-to-end two-step Frumkin deriv, and general-$n$ selectivity boxes |

### Thermodynamics (1)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`phase-eq-nrtl`](studies/phase-eq-nrtl/) · [PDF](studies/phase-eq-nrtl/paper/main.pdf) · [中文](studies/phase-eq-nrtl/README.zh-CN.md) | Full Lean Kernel | Sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy, with a paper-level closed-form reduction to tabulated parameters |

### OrganicAndInorganic (1)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`zz-unimodality-log-concavity`](studies/zz-unimodality-log-concavity/) · [PDF](studies/zz-unimodality-log-concavity/paper/main.pdf) · [中文](studies/zz-unimodality-log-concavity/README.zh-CN.md) | Full Lean Kernel | Unbounded log-concavity failure and unconditional catacondensed unimodality for Clar polynomials |

## Quick Start

```bash
# 1. Read a study (landing page, compiled paper, Chinese deep-dive guide)
ls studies/ && cat studies/lj2d-crystallization/README.md

# 2. Verify one study (print the command first, then run it)
python3 -B scripts/verify.py lj2d-crystallization --dry-run
python3 -B scripts/verify.py lj2d-crystallization

# 3. Check repository integrity (no Lean invocation)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

`python3 -B scripts/verify.py --list` prints all 23 studies grouped by `chemlib` domain with their verification commands. See [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) for the five-minute walkthrough.

## Repository Layout & Documentation

```text
studies/    23 self-contained studies: paper/, README.md, README.zh-CN.md, evidence/, workspaces/
lean/       1,536 root Lake modules: Papers/ (66), ComparatorChallenges/ (8), Conjectures/ (1,462)
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md
registry/   studies.json · workspaces.json · formalization.yaml · statement_hashes.json
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh
vendor/     openai-math-persistence (71 modules, Apache-2.0)
```

- **Documentation:** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`docs/CATALOG.md`](docs/CATALOG.md) — the complete catalog also covers the foundational `lean/Papers/` suites and the `lean/ComparatorChallenges/` statement targets.
- **Immutable archive tags:** `v1.0-chemlib-v0.5.0-archive` preserves the historical pre-`chemlib@v0.9.0` snapshot; `v2.0-pre-cleanup-archive` preserves the complete pre-cleanup tree, including superseded exploratory workspaces and paper archives (`git checkout v2.0-pre-cleanup-archive -- <path>`).
- **Toolchain:** Lean `v4.36.0`, Mathlib `v4.36.0`, [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) `v0.20.0`, pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

<a id="citation"></a>

## License & Citation

Code and manuscripts are released under the Apache-2.0 license ([`LICENSE`](LICENSE)); the vendored `vendor/openai-math-persistence/` proof base retains its upstream Apache-2.0 attribution. Citation metadata is provided in [`CITATION.cff`](CITATION.cff).

```bibtex
@misc{formalchem_research,
  author       = {Hu, Keqin and {FormalChem Collaboration}},
  title        = {{FormalChem-Research}: Machine-Checked Chemistry in Lean 4},
  year         = {2026},
  howpublished = {\url{https://github.com/FormalChem/FormalChem-Research}},
  note         = {Apache-2.0; see CITATION.cff}
}
```

When citing an individual result, cite its compiled paper under `studies/<slug>/paper/` together with the pinned commit of this repository.
