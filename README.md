<div align="center">

# FormalChem-Research

**Machine-checked chemistry in Lean 4 — 19 self-contained studies, each pairing a compiled paper with kernel-verified proofs, verification evidence, and a Chinese deep-dive guide.**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.29.0" src="https://img.shields.io/badge/chemlib-v0.29.0-6f42c1?style=flat-square">
  <img alt="FormalChem v0.6.3" src="https://img.shields.io/badge/FormalChem-v0.6.3-2ea44f?style=flat-square">
  <img alt="License Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<p>
  <a href="https://formalchem.github.io">Portal</a> ·
  <a href="#featured-highlights">Highlights</a> ·
  <a href="#research-studies-19">Studies (19)</a> ·
  <a href="#quick-start">Quick Start</a> ·
  <a href="docs/CATALOG.md">Catalog</a> ·
  <a href="#citation">Citation</a>
</p>

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md)</sub>

</div>

---

## At a Glance

- **v4.0.0 clean native rewrite:** all 19 studies are compiled as one root Lake library `FormalChemResearch` under [`lean/`](lean/), with **6,823 modules / 931,552 lines** (including the root aggregator `FormalChemResearch.lean`, the upstream audit module, the shared `Common/` infrastructure, and the 19 study trees). Every study carries its own `Main.lean` and `Audit.lean`.
- **Machine-checked scale:** **54,545** explicit theorem and lemma declarations, audited by **15,155** `#print axioms` directives — **238** axiom-free and **14,917** using only the standard axioms `{propext, Classical.choice, Quot.sound}`. The longest source file is **787 lines** (0 files over 800 lines), with **0** forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `unsafe`, `implemented_by`, `CSimp`, `allowNonModules`, `Conjectures.`).
- **19 self-contained studies** under [`studies/`](studies/) — **648 compiled paper pages**, a Chinese deep-dive guide for every study, and **566 tracked files / 39.6 MB** (Git tracked blob size, $1\text{ MB}=10^6\text{ bytes}$). The repository tracks **7,438 files** in total.
- **Pinned upstream:** [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) `v0.29.0` (`cffec9b3`) and [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) `v0.6.3` (`f8c2089a`) on `mathlib@v4.36.0` (`fc4f59e5`) and Lean `v4.36.0` (`leanprover/lean4:v4.36.0`). A full upstream stress test across all 19 studies and `Common/` (20 audit ledgers) confirmed **0** mathematical or logical defects in the consumed upstream declarations; the upgrade to `chemlib@v0.29.0` and `FormalChem@v0.6.3` required no upstream API fixes.
- **Verification standard:** every kernel-checked theorem has zero `sorry`, no custom axioms, and depends only on `{propext, Classical.choice, Quot.sound}` (or no axioms at all). Each study states its own trust boundary — what is proved in the Lean kernel, what is certified by exact-arithmetic replay, and what is proved analytically in the paper. All **19/19** `Main.lean` entry points are byte-locked in [`registry/statement_hashes.json`](registry/statement_hashes.json).

| Repository | Role |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | Audited core library providing the official chemistry domain vocabulary and shared definitions. |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | Open incubation platform for new chemistry formalized on top of `chemlib`. |
| **`FormalChem-Research`** (this repository) | Consolidated, citable archive of research studies and their native Lean 4 developments. |
| [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) | Continuum PDE counterpart formalizing analytic layers that complement the discrete formalizations. |
| [`formalchem.github.io`](https://formalchem.github.io) | Public research portal and browsable catalog. |

<a id="featured-highlights"></a>
## Featured Highlights

### Five Consolidated Flagship Monographs

These five studies each unify several prior preprints into one authoritative manuscript; the absorbed pre-consolidation snapshots are preserved in the immutable tag `v3.1-pre-consolidation-archive` (`e5212f93`, restore any directory with `git checkout v3.1-pre-consolidation-archive -- studies/<slug>`).

- **Strict Global Limits in Nonequilibrium Multi-Step Electrocatalysis (3-in-1)** — 72 pages, Full Lean Kernel. Consolidates `electrocatalysis-limits` + `dynamic-electrocatalysis` + `mechanism-falsification` into one theory: static Sabatier/linear-scaling ceilings and Tafel-curvature no-go (Part I); periodic and pulsed-driving envelopes, pure-potential no-go, binding-energy modulation, and capacitive frequency cutoffs (Part II); parameter-free mechanism falsification from macroscopic polarization curves with Frumkin thresholds and spanning-tree response boxes (Part III). Ships study-scoped `tools/` (`dynamic_electrocatalysis`, `mechanism_falsify`). [Study](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文解读](studies/electrocatalysis-limits/README.zh-CN.md)
- **The Fancher–Horowitz Nonequilibrium Response Conjecture System (2-in-1)** — 41 pages, Full Lean Kernel. Consolidates `fancher-horowitz-tur` + `fancher-horowitz-conjecture-c`: sharp rate-only A/B thresholds and adjoint duality together with the fixed-$(W,d)$ Conjecture C theory — circulation minimax duality, all-$N$ binary cuts, and the complete five-state solution. [Study](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文解读](studies/fancher-horowitz-tur/README.zh-CN.md)
- **A Complete Variational Theory of the 2D Untruncated Lennard-Jones (12,6) Potential (3-in-1)** — 70 pages, Full Lean Kernel. Consolidates `lj2d-crystallization` + `lj2d-surface-energy` + `lj2d-clusters-and-morse`: 100% pure Lean 4 finite-cluster global optimality and uniqueness for $N = 4, 5, 6, 7$, shell-resolved $O(\sqrt{N})$ surface-energy lower bounds, and exact zero-gap crystallization. [Study](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文解读](studies/lj2d-crystallization/README.zh-CN.md)
- **Exact Global Optimality and Uniqueness of 3D Lennard-Jones Clusters LJ8 and LJ9 (2-in-1)** — 58 pages, Full Lean Kernel (LJ8) + Lean Kernel & Exact-Rational Replay (LJ9). Consolidates 3D $\mathrm{LJ}_8$ — 100% pure Lean 4, energy width $2 \times 10^{-48}$, zero external premises (Zenodo `10.5281/zenodo.25583006`) — and 3D $\mathrm{LJ}_9$ — Lean 4.36 conditional assembly plus a pure-stdlib Zenodo replay (`10.5281/zenodo.25597237`), energy width $795/2^{157}$; the Part I pure Lean lower bound eliminates the $L_8$ premise; the top-level `LJ9.lean` imports Part I's `Assembly` and `SubclusterFloors` and closes the deletion bound in Lean, while the five-file `Unconditional/LJ9/` layer does not import Part I and the remaining $N=9$ layers keep the explicit `Replay` interface. [Study](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文解读](studies/lj8-global-optimality/README.zh-CN.md)
- **Complete Intersection Classification of Truncated Coupled-Cluster Varieties: CCD and CCSD (2-in-1)** — 48 pages, Full Lean Kernel. Consolidates `coupled-cluster-ccd` + `ccsd-complete-intersection`: complete-intersection classification for all six CCD pairs and four CCSD pairs, the critical CCD case $Z_{\mathrm{CCD}}(4,11)$, five-electron integer rank certificates, and extension to every algebraically closed characteristic-zero field. [Study](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文解读](studies/coupled-cluster-ccd/README.zh-CN.md)

### Additional Highlights

- **Perdew–Sun Exact Exchange** — unconditional kernel proof of the global Perdew–Sun exact-exchange bounds for all finite-rank, trace-class, and compact one-body density matrices in the v4 root library ($D=128$): $C < 1.091996806736$, $C/2^{1/3} < 0.866718439880 < 0.867$, and $F_x < 1.173526710847 < 1.174$, together with the exact two-electron constant $C_2 = C_1 > 1.091817185$. The tighter $D=512$ constants ($C < 1.091839549855$, $F_x < 1.173357712963$) belong to the v3 high-resolution companion archived in `v3.0-pre-overhaul-archive` and were not replayed in v4. [Study](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **Refined Bessis–Moussa–Villani Conjecture at $d = 3, m = 5$** — unconditional resolution of the refined lower-bound conjecture for every order $n \ge 1$, together with the quintic continuum limit. [Study](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)
- **Enzymatic Chemical Reaction Network Theory** — machine-checked resolutions of two open conjectures: Joshi–Nguyen Conjecture 9.1 for every cycle length and Vassena Conjecture 3.1 over the full 16-parameter positive orthant. [Study](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文解读](studies/enzyme-crnt/README.zh-CN.md)
- **Mohar's Median Eigenvalue Conjecture** — $|\lambda_h|, |\lambda_l| \le \sqrt{d-1}$ for every graph of maximum degree at most $d$ and every integer $d \ge 2$, together with counterexamples to the average-degree relaxation and quantitative spectral gaps. [Study](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文解读](studies/mohar-median-eigenvalues/README.zh-CN.md)

## v4.0.0 Native Architecture, Publication Standard & Archive Boundary

- **Single root Lake library:** [`lakefile.toml`](lakefile.toml) declares version `4.0.0` with one library `FormalChemResearch` (`srcDir = "lean"`, `roots = ["FormalChemResearch"]`, `globs = ["FormalChemResearch.*"]`, `defaultTargets = ["FormalChemResearch"]`). Every study lives under `lean/FormalChemResearch/<Study>/` with a `Main.lean` and an `Audit.lean`; there is no `vendor/` directory, no `allowNonModules` option, and no `Conjectures.*` namespace. `warningAsError = true`, `autoImplicit = false`, and `relaxedAutoImplicit = false` are enforced project-wide.
- **Registries in schema v2:** [`registry/formalization.yaml`](registry/formalization.yaml) lists **21** entries (`upstream-audit`, `common`, and the 19 studies; 20 audit targets producing 15,141 registered audit reports); [`registry/studies.json`](registry/studies.json) catalogs the 19 studies; [`registry/workspaces.json`](registry/workspaces.json) records the single root library, 19 rooted verifiers, and 3 external certificate archives (`morse3d`, `lj2d`, `lj8`); [`registry/statement_hashes.json`](registry/statement_hashes.json) locks the SHA-256 digests of all 19 `Main.lean` entry points.
- **Verification entry points:** `scripts/verify.py <slug> [--in-tree-only | --full-replay]`, `scripts/verify_axioms.sh --all-registered`, `scripts/build_all.sh`, and `scripts/v4_link_cache.sh` (optional helper that links a worktree-local `.lake/packages` to a shared prebuilt dependency cache).
- **Unified publication template:** all 19 `studies/<slug>/paper/` directories carry a byte-identical copy of [`templates/formalchem-paper.sty`](templates/formalchem-paper.sty) (typed `\fcPaperMeta` metadata, trust-boundary boxes, shared section/header styling). Figures and TikZ architecture diagrams follow the shared [`templates/formalchem_figstyle.py`](templates/formalchem_figstyle.py) palette and styles; conventions are documented in [`templates/README.md`](templates/README.md).
- **Proofs in mathematical prose:** papers whose main text previously mixed Lean into proofs present layer-B mathematical proofs in the body, with declaration-to-theorem mapping tables moved to the back matter.
- **Study-scoped tools:** supporting Python tools live under `studies/<slug>/tools/` in exactly **3** studies: `electrocatalysis-limits` (including the absorbed `dynamic_electrocatalysis` and `mechanism_falsify` tools), `fancher-horowitz-tur`, and `mlip-mechanism-faithfulness`. There is no top-level `tools/` directory.
- **Historical archives are Git tags, not live paths:** the complete v3 tree (including `lean/Papers/`, `lean/ComparatorChallenges/`, `lean/Conjectures/`, `vendor/openai-math-persistence/`, and the per-study `workspaces/` directories with their `.ARCHIVE.md` pointers) is preserved in the immutable tag **`v3.2-legacy-archive`** (`953dd5fb`). The three heavy non-root directories remain archived in **`v3.0-pre-overhaul-archive`** (`cf85a86c`):
  - `studies/morse8-global-optimality/evidence/morse8_data/orbits/` — 385 files / 286 MB: `git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits`
  - `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` — 3,768 files / 92 MB (v3 `D=128` / `D=512` verifiers): `git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal`
  - `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` — 5,101 files / 33 MB: `git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN`
  - External certificate archives remain permanently available on Zenodo: `10.5281/zenodo.25580820` (`morse8`, 10,710,694,065 bytes), `10.5281/zenodo.25583006` (`lj8`), `10.5281/zenodo.25597237` (`lj9`), and `10.5281/zenodo.25580806` (`lj2d` clusters).

<a id="research-studies-19"></a>
## Research Studies (19)

Grouped by the official [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) domain names. Verification scope: **Full Lean Kernel** = headline results kernel-verified; **Lean Kernel + Exact-Rational Replay** = Lean soundness kernel plus solver-free exact-rational certificates; **Lean Cert + Analytic Paper** = kernel-checked certificate layer with analytic proofs in the paper. Per-study module counts, line counts, theorem counts, axiom audits, and exact commands are in [`docs/CATALOG.md`](docs/CATALOG.md).

### QuantumChemistry (6)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | Lean Cert + Analytic Paper | Beryllium ionization bound $N_c(4) \le 6$ |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | Full Lean Kernel | CCD + CCSD merged flagship (48 pages): complete intersection classification of the truncated CCD and CCSD cluster varieties (6 CCD pairs, 4 CCSD pairs), five-electron integer rank certificates, and characteristic-zero field extension |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | Lean Cert + Analytic Paper | Quantitative Hohenberg–Kohn inversion for 3D Coulomb systems |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | Lean Cert + Analytic Paper | Conditional single-nucleus Neon-like counterexample to the Müller lower-bound conjecture at $q = 2$ (given external $Z^0$ endpoints), two-sided CHF failure, and sharp He-like ($N = 2$) exponent $\alpha_c = 1/2$ |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | Full Lean Kernel | Global Perdew–Sun exact-exchange bounds $C < 1.091996806736$, $C/2^{1/3} < 0.866718439880 < 0.867$, $F_x < 1.173526710847 < 1.174$, and $C_2 = C_1 > 1.091817185$ (v4 root-library $D=128$ result; the tighter $D=512$ constants $C < 1.091839549855$, $F_x < 1.173357712963$ are the v3 companion archived in `v3.0-pre-overhaul-archive`, not replayed in v4) |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | Full Lean Kernel | $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$ |

### Structure (3)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | Full Lean Kernel (LJ8) + Lean Kernel & Exact-Rational Replay (LJ9) | 3D $\mathrm{LJ}_8$ + $\mathrm{LJ}_9$ merged flagship (58 pages): pure Lean 4 global optimality and $E(3) \times S_8$ uniqueness of $\mathrm{LJ}_8$ ($C_s$ capped pentagonal bipyramid; energy width $2 \times 10^{-48}$; zero external premises) and exact global optimality and $E(3) \times S_9$ uniqueness of $\mathrm{LJ}_9$ ($C_{2v}$ tricapped trigonal prism; energy width $795/2^{157}$; Zenodo `10.5281/zenodo.25597237` stdlib replay) |
| [`mohar-median-eigenvalues`](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文](studies/mohar-median-eigenvalues/README.zh-CN.md) | Full Lean Kernel | Resolution of Mohar's median eigenvalue conjecture and quantitative spectral gaps |
| [`morse8-global-optimality`](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文](studies/morse8-global-optimality/README.zh-CN.md) | Full Lean Kernel | Global optimality and uniqueness of the 3D eight-particle Morse cluster at $\rho = 3$; v4 in-tree verification covers the 111-module core, 113 dynamic cover shards, and the archived orbit shard samples `7_0.json` / `8_390.json`, while the full 10.7 GB Zenodo dataset replay (9,194 shards, `--full-replay`) has not been rerun in v4 (the original full replay record is retained in the v3 archive) |

### Kinetics (3)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`catalysis-hopf-erk`](studies/catalysis-hopf-erk/) · [PDF](studies/catalysis-hopf-erk/paper/main.pdf) · [中文](studies/catalysis-hopf-erk/README.zh-CN.md) | Full Lean Kernel | Tristability and five positive steady states in the full ERK network: disproof of Conjecture 5.10 with sharp spectral/Hurwitz certificates |
| [`enzyme-crnt`](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文](studies/enzyme-crnt/README.zh-CN.md) | Full Lean Kernel | Two open conjectures in enzymatic chemical reaction network theory resolved |
| [`lower-endotactic-persistence`](studies/lower-endotactic-persistence/) · [PDF](studies/lower-endotactic-persistence/paper/main.pdf) · [中文](studies/lower-endotactic-persistence/README.zh-CN.md) | Full Lean Kernel | Uniform persistence of bounded trajectories in arbitrary-dimension lower-endotactic reaction networks |

### MaterialsAndSolidState (1)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`lj2d-crystallization`](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文](studies/lj2d-crystallization/README.zh-CN.md) | Full Lean Kernel | 2D LJ 3-in-1 merged flagship (70 pages): 100% pure Lean 4 global optimality and uniqueness of finite clusters $N = 4, 5, 6, 7$, shell-resolved $O(\sqrt{N})$ surface-energy lower bounds, and exact zero-gap crystallization for the untruncated Lennard-Jones (12,6) potential |

### StatisticalMechanics (2)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | Full Lean Kernel | Fancher–Horowitz A/B + Conjecture C merged flagship (41 pages): sharp rate-only thresholds and adjoint duality together with circulation minimax duality, all-$N$ binary cuts, and the complete five-state solution |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | Full Lean Kernel | Refined BMV lower-bound conjecture at $d = 3, m = 5$ for all $n \ge 1$ and the continuum limit |

### Electrochemistry (2)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | Full Lean Kernel | Electrocatalysis 3-in-1 merged flagship (72 pages): strict static kinetic–thermodynamic limits, periodic/pulsed-driving envelopes, and parameter-free mechanism falsification from macroscopic polarization curves; includes study-scoped `tools/` |
| [`mlip-mechanism-faithfulness`](studies/mlip-mechanism-faithfulness/) · [PDF](studies/mlip-mechanism-faithfulness/paper/main.pdf) · [中文](studies/mlip-mechanism-faithfulness/README.zh-CN.md) | Full Lean Kernel | Machine-checked transfer bounds for MLIP potential-surface errors, saddle persistence, OER/HER ranking, and physical degree of rate control |

### Thermodynamics (1)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`phase-eq-nrtl`](studies/phase-eq-nrtl/) · [PDF](studies/phase-eq-nrtl/paper/main.pdf) · [中文](studies/phase-eq-nrtl/README.zh-CN.md) | Full Lean Kernel | Sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy, with a kernel-verified closed-form criterion in tabulated parameters |

### OrganicAndInorganic (1)

| Study · PDF · 中文 | Verification | Result |
|---|---|---|
| [`zz-unimodality-log-concavity`](studies/zz-unimodality-log-concavity/) · [PDF](studies/zz-unimodality-log-concavity/paper/main.pdf) · [中文](studies/zz-unimodality-log-concavity/README.zh-CN.md) | Full Lean Kernel | Unbounded log-concavity failure and unconditional catacondensed unimodality for Clar polynomials |

<a id="quick-start"></a>
## Quick Start

```bash
# 1. Read a study (landing page, compiled paper, Chinese deep-dive guide)
ls studies/ && cat studies/lj2d-crystallization/README.md

# 2. Verify one study's native modules (print the command first, then run it)
python3 -B scripts/verify.py lj2d-crystallization --dry-run
python3 -B scripts/verify.py lj2d-crystallization --in-tree-only

# 3. Build the whole library and audit all registered declarations
bash scripts/build_all.sh
scripts/verify_axioms.sh --all-registered

# 4. Check repository integrity (no Lean invocation)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

`check_repo.py --skip-axioms` validates the 19 `Main.lean` entry-point locks, registry paths, archived paths, study registry, native module mapping, case collisions, tracked cache files, zero broken relative links, the v3 paper checks (19/19 style copies byte-identical to `templates/formalchem-paper.sty` and 19/19 PDF `Title`/`Author` metadata), zero TeX intermediates, and the Lake `srcDir`; drop `--skip-axioms` to also run `scripts/verify_axioms.sh --all-registered`. `python3 -B scripts/verify.py --list` prints all 19 studies grouped by `chemlib` domain with their verification commands. See [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) for the five-minute walkthrough.

## Repository Layout & Documentation

```text
studies/    19 self-contained studies: paper/, README.md, README.zh-CN.md, evidence/, tools/ (3 studies)
lean/       Single root Lake library FormalChemResearch: 6,823 modules (root aggregator, UpstreamAudit, Common/, 19 study trees)
templates/  formalchem-paper.sty · formalchem_figstyle.py · README.md (v3.0 publication standard)
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md
registry/   studies.json · workspaces.json · formalization.yaml · statement_hashes.json (schema v2)
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh · build_queue.sh · v4_link_cache.sh
```

- **Documentation:** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`docs/CATALOG.md`](docs/CATALOG.md) — the catalog lists every study's native Lean tree, measured scale, axiom audit, and verification command, together with the shared `Common/` infrastructure and upstream audit module.
- **Immutable archive tags:** `v3.2-legacy-archive` (`953dd5fb`) preserves the last v3 tree before the v4 native rewrite, including `lean/Papers/`, `lean/ComparatorChallenges/`, `lean/Conjectures/`, `vendor/openai-math-persistence/`, and all per-study `workspaces/` directories; `v3.1-pre-consolidation-archive` (`e5212f93`) preserves all 26 pre-consolidation studies, including the 7 absorbed study directories; `v3.0-pre-overhaul-archive` (`cf85a86c`) preserves the pre-slim-down v3.0 tree, including the three archived heavy directories listed above and their verification assets; `v2.0-pre-cleanup-archive` preserves the complete pre-cleanup tree, including superseded exploratory workspaces and paper archives; `v1.0-chemlib-v0.5.0-archive` preserves the historical pre-`chemlib@v0.9.0` snapshot. Recover any path from a tag with `git checkout <tag> -- <path>`.
- **Toolchain:** Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`), [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) `v0.29.0` (`cffec9b3`), [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) `v0.6.3` (`f8c2089a`), pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

<a id="citation"></a>

## License & Citation

Code and manuscripts are released under the Apache-2.0 license ([`LICENSE`](LICENSE)); pinned dependencies (`chemlib`, `FormalChem`, Mathlib) retain their upstream licenses. Citation metadata is provided in [`CITATION.cff`](CITATION.cff).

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
