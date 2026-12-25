<div align="center">

# FormalChem-Research

**Machine-checked chemistry in Lean 4 — 26 self-contained studies, each pairing a compiled paper with kernel-verified proofs, verification evidence, and a Chinese deep-dive guide.**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.20.0" src="https://img.shields.io/badge/chemlib-v0.20.0-6f42c1?style=flat-square">
  <img alt="License Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<p>
  <a href="https://formalchem.github.io">Portal</a> ·
  <a href="#featured-highlights">Highlights</a> ·
  <a href="#research-studies-26">Studies (26)</a> ·
  <a href="#quick-start">Quick Start</a> ·
  <a href="docs/CATALOG.md">Catalog</a> ·
  <a href="#citation">Citation</a>
</p>

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md)</sub>

</div>

---

## At a Glance

- **26 self-contained studies** under [`studies/`](studies/) — **633 compiled paper pages**, a Chinese deep-dive guide for every study, and **2,681 `.lean` files in the tree**: **2,452** under the root [`lean/`](lean/) Lake libraries (`Papers` 66, `ComparatorChallenges` 8, `Conjectures` 2,378), **158** under `studies/`, plus **71** vendored `GACPersistence` modules (**2,523 root Lake modules** in total). The repository tracks **3,382 files** in total; `studies/` holds **772 files / 43.7 MB** (Git tracked blob size, $1\text{ MB}=10^6\text{ bytes}$).
- **Verification standard:** every kernel-checked theorem has zero `sorry`, no custom axioms, and depends only on `{propext, Classical.choice, Quot.sound}`. Each study states its own trust boundary — what is proved in the Lean kernel, what is certified by exact-arithmetic replay, and what is proved analytically in the paper. All **19/19** audited statement files remain byte-locked in [`registry/statement_hashes.json`](registry/statement_hashes.json).

| Repository | Role |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | Audited core library providing the official chemistry domain vocabulary and shared definitions. |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | Open incubation platform for new chemistry formalized on top of `chemlib`. |
| **`FormalChem-Research`** (this repository) | Consolidated, citable archive of research studies, frontier conjecture developments, and comparator challenges. |
| [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) | Continuum PDE counterpart formalizing analytic layers that complement the discrete formalizations. |
| [`formalchem.github.io`](https://formalchem.github.io) | Public research portal and browsable catalog. |

## Featured Highlights

- **3D Eight-Particle Lennard–Jones Cluster: Unconditional Lean 4 Proof (v4)** — 100% pure Lean 4.36.0 global optimality and $E(3) \times S_8$ uniqueness of the $C_s$ capped pentagonal bipyramid with zero external mathematical premises, enclosing the minimum in a closed interval of width $2 \times 10^{-48}$; all 1,055/1,055 non-candidate trees (4,826/4,826 leaves) emitted by the untrusted certificate generator are compiled and audited directly by the Lean kernel (mainline unconditional-entry audit: 1,854 modules, 165,310 declarations, 163,187 theorem dependencies, standard axioms only, 0 runtime dependencies), with the Zenodo archive `10.5281/zenodo.25583006` retained for independent Python cross-check. [Study](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文解读](studies/lj8-global-optimality/README.zh-CN.md)
- **Fancher–Horowitz Conjecture C: Circulation Minimax, All-$N$ Binary Cuts, and Complete Five-State Solution** — fixed-$(W,d)$ Conjecture C theory in 66 new Lean 4 modules (15,814 lines, 544 public theorems): circulation minimax duality with a $\le 2N-2$-arc sparse reduction, the arbitrary-side bounded-head reduction $\mathrm{MixedAt}\,k \iff \mathrm{BoundedHead}\,k\,(4k-3)$ and Gate 2, a zero-weight sink-component induction proving all $2^N-2$ binary cuts for every $N$, an unconditional five-state solution (34,059 labelled / 306 $S_5$-orbits / 62/62 eligible orbits kernel-certified), and all-$N$ cycle-aligned, single-source marginal, one-nonconstant-row, and local support bounds; external six-state exact-arithmetic evidence is reported separately outside the Lean kernel. [Study](studies/fancher-horowitz-conjecture-c/) · [PDF](studies/fancher-horowitz-conjecture-c/paper/main.pdf) · [中文解读](studies/fancher-horowitz-conjecture-c/README.zh-CN.md)
- **Pulsed Electrocatalysis: Strict Limits and Design Rules** — a machine-checked envelope theory for periodic operation: a universal dynamic envelope bound for any periodic occupation measure, a pure-potential pulsing no-go theorem, a binding-energy-modulation envelope with a two-step linear-scaling closed form and convexity threshold $u_c = 2\ln[(1-\alpha)/\alpha]$, a slow-pulse selectivity bound, and an electrolyzer capacitive frequency cutoff. [Study](studies/dynamic-electrocatalysis/) · [PDF](studies/dynamic-electrocatalysis/paper/main.pdf) · [中文解读](studies/dynamic-electrocatalysis/README.zh-CN.md)
- **Parameter-Free Falsification of Electrocatalytic Mechanisms** — curvature, inversion, and order-transfer-coefficient theory that falsifies mechanisms directly from macroscopic polarization curves: a Tafel curvature no-go theorem with a smooth coupled boundary layer, the exact Frumkin curvature threshold with end-to-end two-step inversion, an RDS-free reaction-order/transfer-coefficient cone, and spanning-tree response boxes for arbitrary linear networks. [Study](studies/mechanism-falsification/) · [PDF](studies/mechanism-falsification/paper/main.pdf) · [中文解读](studies/mechanism-falsification/README.zh-CN.md)
- **Perdew–Sun Exact Exchange** — unconditional kernel proof of the global Perdew–Sun exact-exchange bounds for all finite-rank, trace-class, and compact one-body density matrices: $C < 1.09183955 < 1.091840$, $C/2^{1/3} < 0.867$, and $F_x < 1.17335772 < 1.174$, together with the exact two-electron constant $C_2 = C_1 > 1.091817185$. [Study](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **Refined Bessis–Moussa–Villani Conjecture at $d = 3, m = 5$** — unconditional resolution of the refined lower-bound conjecture for every order $n \ge 1$, together with the quintic continuum limit. [Study](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)
- **Enzymatic Chemical Reaction Network Theory** — machine-checked resolutions of two open conjectures: Joshi–Nguyen Conjecture 9.1 for every cycle length and Vassena Conjecture 3.1 over the full 16-parameter positive orthant. [Study](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文解读](studies/enzyme-crnt/README.zh-CN.md)
- **Mohar's Median Eigenvalue Conjecture** — $|\lambda_h|, |\lambda_l| \le \sqrt{d-1}$ for every graph of maximum degree at most $d$ and every integer $d \ge 2$, together with counterexamples to the average-degree relaxation and quantitative spectral gaps. [Study](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文解读](studies/mohar-median-eigenvalues/README.zh-CN.md)

## v3.0 Publication Standard & Repository Slim-Down

- **Unified publication template:** all 26 `studies/<slug>/paper/` directories carry a byte-identical copy of [`templates/formalchem-paper.sty`](templates/formalchem-paper.sty) (typed `\fcPaperMeta` metadata, trust-boundary boxes, shared section/header styling). Figures and TikZ architecture diagrams follow the shared [`templates/formalchem_figstyle.py`](templates/formalchem_figstyle.py) palette and styles; conventions are documented in [`templates/README.md`](templates/README.md).
- **Proofs in mathematical prose:** all 17 papers whose main text previously mixed Lean into proofs now present layer-B mathematical proofs in the body, with declaration-to-theorem mapping tables moved to the back matter.
- **Study-scoped tools:** supporting Python tools live under `studies/<slug>/tools/` (`dynamic-electrocatalysis`, `fancher-horowitz-tur`, `mechanism-falsification`, `mlip-mechanism-faithfulness`). There is no top-level `tools/` directory; the previously unused search-tooling directory has been removed from the public repository.
- **Slimmed tree, lossless archive:** relative to the immutable tag `v3.0-pre-overhaul-archive` (`cf85a86c`), tracked files fell from **11,628 to 3,382** (`-70.9%`) and `studies/` from **9,900 files / 442.7 MB to 772 files / 43.7 MB** Git tracked blob size (`-92.2%` files, `-90.1%` volume). The 19/19 statement locks are unchanged and verified. Three heavy non-root directories are archived in that tag, each with a sibling `.ARCHIVE.md` pointer:
  - `studies/morse8-global-optimality/evidence/morse8_data/orbits/` — 385 files / 286 MB ([`orbits.ARCHIVE.md`](studies/morse8-global-optimality/evidence/morse8_data/orbits.ARCHIVE.md)): `git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits`
  - `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` — 3,768 files / 92 MB ([`Stage8Universal.ARCHIVE.md`](studies/perdew-sun-exact-exchange/workspaces/Stage8Universal.ARCHIVE.md)): `git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal`
  - `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` — 5,101 files / 33 MB ([`Phase7D3M5AllN.ARCHIVE.md`](studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN.ARCHIVE.md)): `git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN`

## Research Studies (26)

Grouped by the official [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) domain names. Verification scope: **Full Lean Kernel** = headline results kernel-verified; **Lean Kernel + Exact-Rational Replay** = Lean soundness kernel plus solver-free exact-rational certificates; **Lean Cert + Analytic Paper** = kernel-checked certificate layer with analytic proofs in the paper.

### QuantumChemistry (7)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | Lean Cert + Analytic Paper | Beryllium ionization bound $N_c(4) \le 6$ |
| [`ccsd-complete-intersection`](studies/ccsd-complete-intersection/) · [PDF](studies/ccsd-complete-intersection/paper/main.pdf) · [中文](studies/ccsd-complete-intersection/README.zh-CN.md) | Full Lean Kernel | Complete intersection classification of the CCSD truncated cluster variety |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | Lean Cert + Analytic Paper | Quantitative Hohenberg–Kohn inversion for 3D Coulomb systems |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | Full Lean Kernel | Complete intersection classification of the CCD truncated cluster variety |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | Lean Cert + Analytic Paper | Conditional single-nucleus Neon-like counterexample to the Müller lower-bound conjecture at $q = 2$ (given external $Z^0$ endpoints), two-sided CHF failure, and sharp He-like ($N = 2$) exponent $\alpha_c = 1/2$ |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | Full Lean Kernel | Global Perdew–Sun exact-exchange bounds $C < 1.09183955 < 1.091840$, $F_x < 1.17335772 < 1.174$, and $C_2 = C_1 > 1.091817185$ |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | Full Lean Kernel | $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$ |

### Structure (5)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`lj2d-clusters-and-morse`](studies/lj2d-clusters-and-morse/) · [PDF](studies/lj2d-clusters-and-morse/paper/main.pdf) · [中文](studies/lj2d-clusters-and-morse/README.zh-CN.md) | Full Lean Kernel | Unconditional 100% pure Lean 4 global optimality and uniqueness of 2D Lennard–Jones clusters for $N = 4, 5, 6, 7$ |
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | Full Lean Kernel | Unconditional 100% pure Lean 4 global optimality and $E(3) \times S_8$ uniqueness of the 3D eight-particle Lennard–Jones cluster ($C_s$ capped pentagonal bipyramid; energy interval width $2 \times 10^{-48}$; 208 in-tree modules / 140,826 lines; Zenodo `10.5281/zenodo.25583006` retained for independent Python cross-check) |
| [`lj9-global-optimality`](studies/lj9-global-optimality/) · [PDF](studies/lj9-global-optimality/paper/main.pdf) · [中文](studies/lj9-global-optimality/README.zh-CN.md) | Lean Kernel + Exact-Rational Replay | Exact global optimality and uniqueness of the 3D nine-particle Lennard–Jones cluster ($C_{2v}$ tricapped trigonal prism; energy width $795/2^{157}$ around $-24.11336043364718\ldots$, aiXiv:2612.10218): Lean 4.36.0 6 modules / 782 lines / 38 public theorems (standard axioms; `lake build Conjectures.LJ9GlobalMin.Audit`) plus a pure-Python stdlib five-layer replay archive (Zenodo DOI `10.5281/zenodo.25597237`: 8,863/8,863 non-candidate weak graphs excluded, 109,176 exact rational certificates, 41-node candidate tree, 0 failures, 0 open leaves, 0 GPU); $L_5, L_6, L_7$ proved unconditionally in pure Lean, with sole upstream premise $L_8 \ge -19821489193/10^9$ from companion 3D LJ8 (Zenodo DOI `10.5281/zenodo.25583006`) |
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

### StatisticalMechanics (3)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`fancher-horowitz-conjecture-c`](studies/fancher-horowitz-conjecture-c/) · [PDF](studies/fancher-horowitz-conjecture-c/paper/main.pdf) · [中文](studies/fancher-horowitz-conjecture-c/README.zh-CN.md) | Full Lean Kernel | Circulation minimax duality, all-$N$ binary cuts, and the complete five-state solution of the Fancher–Horowitz Conjecture C (66 new modules / 15,814 lines / 544 public theorems; external six-state exact-arithmetic evidence reported separately outside the Lean kernel) |
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | Full Lean Kernel | Sharp thresholds and machine-checked verification of the Fancher–Horowitz response conjectures |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | Full Lean Kernel | Refined BMV lower-bound conjecture at $d = 3, m = 5$ for all $n \ge 1$ and the continuum limit |

### Electrochemistry (4)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | Full Lean Kernel | Strict global kinetic–thermodynamic limits in multi-step electrocatalysis |
| [`dynamic-electrocatalysis`](studies/dynamic-electrocatalysis/) · [PDF](studies/dynamic-electrocatalysis/paper/main.pdf) · [中文](studies/dynamic-electrocatalysis/README.zh-CN.md) | Full Lean Kernel | Strict limits and design rules for pulsed electrocatalysis: machine-checked envelope theory from pure-potential no-go to capacitive frequency cutoffs, with a continuous periodic-orbit bridge and general $n_i\ge0$ ceilings |
| [`mlip-mechanism-faithfulness`](studies/mlip-mechanism-faithfulness/) · [PDF](studies/mlip-mechanism-faithfulness/paper/main.pdf) · [中文](studies/mlip-mechanism-faithfulness/README.zh-CN.md) | Full Lean Kernel | Machine-checked transfer bounds for MLIP potential-surface errors, saddle persistence, OER/HER ranking, and physical degree of rate control |
| [`mechanism-falsification`](studies/mechanism-falsification/) · [PDF](studies/mechanism-falsification/paper/main.pdf) · [中文](studies/mechanism-falsification/README.zh-CN.md) | Full Lean Kernel | Parameter-free falsification of electrocatalytic mechanisms from macroscopic polarization curves: smooth boundary-layer curvature, end-to-end two-step Frumkin deriv, and general-$n$ selectivity boxes |

### Thermodynamics (1)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`phase-eq-nrtl`](studies/phase-eq-nrtl/) · [PDF](studies/phase-eq-nrtl/paper/main.pdf) · [中文](studies/phase-eq-nrtl/README.zh-CN.md) | Full Lean Kernel | Sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy, with a kernel-verified closed-form criterion in tabulated parameters |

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

`check_repo.py --skip-axioms` runs the v3 paper checks by default (26/26 style copies byte-identical to `templates/formalchem-paper.sty` and 26/26 PDF `Title`/`Author` metadata); `--require-v3-papers` is a compatibility no-op and `--skip-v3-papers` skips them for debugging. `python3 -B scripts/verify.py --list` prints all 26 studies grouped by `chemlib` domain with their verification commands. See [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) for the five-minute walkthrough.

## Repository Layout & Documentation

```text
studies/    26 self-contained studies: paper/, README.md, README.zh-CN.md, evidence/, workspaces/, tools/ (where applicable)
lean/       2,452 root Lake modules: Papers/ (66), ComparatorChallenges/ (8), Conjectures/ (2,378)
templates/  formalchem-paper.sty · formalchem_figstyle.py · README.md (v3.0 publication standard)
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md
registry/   studies.json · workspaces.json · formalization.yaml · statement_hashes.json
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh · build_queue.sh
vendor/     openai-math-persistence (71 modules, Apache-2.0)
```

- **Documentation:** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`docs/CATALOG.md`](docs/CATALOG.md) — the complete catalog also covers the foundational `lean/Papers/` suites and the `lean/ComparatorChallenges/` statement targets.
- **Immutable archive tags:** `v3.0-pre-overhaul-archive` (`cf85a86c`) preserves the pre-slim-down v3.0 tree, including the three archived directories listed above and their full verification assets; `v2.0-pre-cleanup-archive` preserves the complete pre-cleanup tree, including superseded exploratory workspaces and paper archives; `v1.0-chemlib-v0.5.0-archive` preserves the historical pre-`chemlib@v0.9.0` snapshot. Recover any path from a tag with `git checkout <tag> -- <path>` (the sibling `.ARCHIVE.md` pointers also give an isolated temporary-worktree recipe).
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
