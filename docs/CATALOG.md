# Unified Catalog

This catalog lists every formalized result in FormalChem-Research v4.0.0, grouped strictly by the
official [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) domain names. All 19 studies
are compiled as native modules of the single root Lake library `FormalChemResearch` under
[`lean/FormalChemResearch/`](../lean/FormalChemResearch/).

| Domain | Studies |
|---|---:|
| `QuantumChemistry` | 6 |
| `MaterialsAndSolidState` | 1 |
| `Structure` | 3 |
| `Kinetics` | 3 |
| `Electrochemistry` | 2 |
| `StatisticalMechanics` | 2 |
| `Thermodynamics` | 1 |
| `OrganicAndInorganic` | 1 |
| **Total** | **19** |

**Library-wide measured totals** (Lean `v4.36.0`, Mathlib `v4.36.0`, `chemlib@v0.29.0`,
`FormalChem@v0.6.3`; build exit 0 with 0 warnings and 0 errors): **6,823 modules / 931,552 lines**,
**54,545** explicit theorem and lemma declarations, and **15,155** `#print axioms` directives —
**238** axiom-free and **14,917** standard-axioms-only (`{propext, Classical.choice, Quot.sound}`).
The longest source file is 787 lines; there are 0 files over 800 lines, 0 forbidden tokens
(`sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `unsafe`, `implemented_by`, `CSimp`,
`allowNonModules`, `Conjectures.`), and 0 module header errors.

---

## 1. Research studies (`studies/`, 19)

Each study bundles a compiled paper (`paper/`, on the unified `templates/formalchem-paper.sty`
template), an English landing page (`README.md`), a Chinese deep-dive guide (`README.zh-CN.md`),
and — where present — `evidence/` and study-scoped `tools/`. The 19 papers total **647 compiled
pages**; the `studies/` tree holds **566 tracked files / 39.6 MB** (Git tracked blob size).
Each study has a native module tree under `lean/FormalChemResearch/<Study>/` with a `Main.lean`
entry point and an `Audit.lean` (`#print axioms`) module. The 19 `Main.lean` entry points are
byte-locked in [`registry/statement_hashes.json`](../registry/statement_hashes.json).

The 19 studies are the refined result of consolidating 26 prior studies through 5 unified flagship
monographs; the complete pre-consolidation snapshot of all 26 individual studies (including the 7
absorbed study directories) is preserved losslessly in the immutable tag
`v3.1-pre-consolidation-archive` (`e5212f93`), recoverable with
`git checkout v3.1-pre-consolidation-archive -- studies/<slug>`. The v3 tree with the former
`lean/Papers/`, `lean/ComparatorChallenges/`, `lean/Conjectures/`, `vendor/`, and per-study
`workspaces/` directories is preserved in the immutable tag `v3.2-legacy-archive` (`953dd5fb`).

Run `python3 -B scripts/verify.py --list` for per-study verification commands, or
`python3 -B scripts/verify.py <slug> --in-tree-only` to run one.

### `QuantumChemistry` (6)

| Study | Paper · 中文 | Lean tree | Scale (modules / lines / theorems / audits) | Verification | Verify command | Result |
|---|---|---|---|---|---|---|
| [`be-ionization/`](../studies/be-ionization/) | [PDF](../studies/be-ionization/paper/main.pdf) · [中文](../studies/be-ionization/README.zh-CN.md) | [`BeIonization/`](../lean/FormalChemResearch/BeIonization/) | 11 / 1,999 / 114 / 39 | Lean Cert + Analytic Paper | `lake build FormalChemResearch.BeIonization.Main FormalChemResearch.BeIonization.Audit` | Beryllium ionization bound $N_c(4) \le 6$ |
| [`coupled-cluster-ccd/`](../studies/coupled-cluster-ccd/) | [PDF](../studies/coupled-cluster-ccd/paper/main.pdf) · [中文](../studies/coupled-cluster-ccd/README.zh-CN.md) | [`CoupledCluster/`](../lean/FormalChemResearch/CoupledCluster/) | 135 / 35,745 / 1,467 / 135 | Full Lean Kernel | `lake build FormalChemResearch.CoupledCluster.Main FormalChemResearch.CoupledCluster.Audit` | CCD + CCSD merged flagship (48 pages): complete intersection classification of the truncated CCD and CCSD cluster varieties (6 CCD pairs, 4 CCSD pairs), five-electron integer rank certificates, and characteristic-zero field extension |
| [`coulomb-hk-vrep/`](../studies/coulomb-hk-vrep/) | [PDF](../studies/coulomb-hk-vrep/paper/main.pdf) · [中文](../studies/coulomb-hk-vrep/README.zh-CN.md) | [`CoulombHKVRep/`](../lean/FormalChemResearch/CoulombHKVRep/) | 17 / 4,928 / 239 / 233 (6 axiom-free) | Lean Cert + Analytic Paper | `lake build FormalChemResearch.CoulombHKVRep.Main FormalChemResearch.CoulombHKVRep.Audit` | Quantitative Hohenberg–Kohn inversion for 3D Coulomb systems |
| [`muller-q2-atomic/`](../studies/muller-q2-atomic/) | [PDF](../studies/muller-q2-atomic/paper/main.pdf) · [中文](../studies/muller-q2-atomic/README.zh-CN.md) | [`MullerQ2Atomic/`](../lean/FormalChemResearch/MullerQ2Atomic/) | 13 / 1,214 / 68 / 66 | Lean Cert + Analytic Paper | `lake build FormalChemResearch.MullerQ2Atomic.Main FormalChemResearch.MullerQ2Atomic.Audit` | Müller lower-bound conjecture fails for physical spin $q=2$ (conditional on external $Z^0$ endpoints); two-sided CHF failure; sharp He-like exponent $\alpha_c = 1/2$ |
| [`perdew-sun-exact-exchange/`](../studies/perdew-sun-exact-exchange/) | [PDF](../studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](../studies/perdew-sun-exact-exchange/README.zh-CN.md) | [`PerdewSunFx/`](../lean/FormalChemResearch/PerdewSunFx/) | 1,235 / 87,134 / 6,905 / 6,781 (9 axiom-free) | Full Lean Kernel | `lake build FormalChemResearch.PerdewSunFx.Main FormalChemResearch.PerdewSunFx.Audit` | v4 root-library $D=128$ bounds $C < 1.091996806736$, $C/2^{1/3} < 0.866718439880 < 0.867$, $F_x < 1.173526710847 < 1.174$, and $C_2 = C_1 > 1.091817185$; the tighter $D=512$ constants $C < 1.091839549855$, $F_x < 1.173357712963$ are the v3 companion archived in `v3.0-pre-overhaul-archive`, not replayed in v4 |
| [`universal-ionization-67/`](../studies/universal-ionization-67/) | [PDF](../studies/universal-ionization-67/paper/main.pdf) · [中文](../studies/universal-ionization-67/README.zh-CN.md) | [`UniversalIonization/`](../lean/FormalChemResearch/UniversalIonization/) | 727 / 229,326 / 9,133 / 238 | Full Lean Kernel | `lake build FormalChemResearch.UniversalIonization.Main FormalChemResearch.UniversalIonization.Audit` | $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$ |

### `MaterialsAndSolidState` (1)

| Study | Paper · 中文 | Lean tree | Scale (modules / lines / theorems / audits) | Verification | Verify command | Result |
|---|---|---|---|---|---|---|
| [`lj2d-crystallization/`](../studies/lj2d-crystallization/) | [PDF](../studies/lj2d-crystallization/paper/main.pdf) · [中文](../studies/lj2d-crystallization/README.zh-CN.md) | [`LJ2DCrystallization/`](../lean/FormalChemResearch/LJ2DCrystallization/) | 760 / 157,545 / 4,090 / 59 | Full Lean Kernel | `lake build FormalChemResearch.LJ2DCrystallization.Main FormalChemResearch.LJ2DCrystallization.Audit` | 2D LJ 3-in-1 merged flagship (70 pages): 100% pure Lean 4 global optimality and uniqueness of finite clusters $N = 4, 5, 6, 7$, shell-resolved $O(\sqrt{N})$ surface-energy lower bounds, and exact zero-gap crystallization for the untruncated Lennard-Jones (12,6) potential |

### `Structure` (3)

| Study | Paper · 中文 | Lean tree | Scale (modules / lines / theorems / audits) | Verification | Verify command | Result |
|---|---|---|---|---|---|---|
| [`lj8-global-optimality/`](../studies/lj8-global-optimality/) | [PDF](../studies/lj8-global-optimality/paper/main.pdf) · [中文](../studies/lj8-global-optimality/README.zh-CN.md) | [`LJ8GlobalMin/`](../lean/FormalChemResearch/LJ8GlobalMin/) | 465 / 150,043 / 1,860 / 89 | Full Lean Kernel (LJ8) + Lean Kernel & Exact-Rational Replay (LJ9) | `lake build FormalChemResearch.LJ8GlobalMin.Main FormalChemResearch.LJ8GlobalMin.Audit` | 3D LJ8 + LJ9 merged flagship (57 pages): unconditional 100% pure Lean 4 global optimality and $E(3) \times S_8$ uniqueness of $\mathrm{LJ}_8$ ($C_s$ capped pentagonal bipyramid; energy width $2 \times 10^{-48}$; zero external premises; Zenodo `10.5281/zenodo.25583006`) and exact global optimality and $E(3) \times S_9$ uniqueness of $\mathrm{LJ}_9$ ($C_{2v}$ tricapped trigonal prism; energy width $795/2^{157}$; pure-stdlib Zenodo replay `10.5281/zenodo.25597237`) |
| [`mohar-median-eigenvalues/`](../studies/mohar-median-eigenvalues/) | [PDF](../studies/mohar-median-eigenvalues/paper/main.pdf) · [中文](../studies/mohar-median-eigenvalues/README.zh-CN.md) | [`MoharMedians/`](../lean/FormalChemResearch/MoharMedians/) | 76 / 17,521 / 683 / 109 | Full Lean Kernel | `lake build FormalChemResearch.MoharMedians.Main FormalChemResearch.MoharMedians.Audit` | Resolution of Mohar's median eigenvalue conjecture and quantitative spectral gaps |
| [`morse8-global-optimality/`](../studies/morse8-global-optimality/) | [PDF](../studies/morse8-global-optimality/paper/main.pdf) · [中文](../studies/morse8-global-optimality/README.zh-CN.md) | [`Morse8GlobalMin/`](../lean/FormalChemResearch/Morse8GlobalMin/) | 111 / 13,768 / 695 / 45 | Full Lean Kernel | `lake build FormalChemResearch.Morse8GlobalMin.Main FormalChemResearch.Morse8GlobalMin.Audit` · `python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py` | Global optimality and uniqueness of the 3D eight-particle Morse cluster at $\rho = 3$; v4 in-tree verification covers the 111-module core, 113 dynamic cover shards, and the archived orbit shard samples `7_0.json` / `8_390.json`; the full 10.7 GB Zenodo dataset replay (9,194 shards, `--full-replay`) has not been rerun in v4 (original full replay record retained in the v3 archive) |

### `Kinetics` (3)

| Study | Paper · 中文 | Lean tree | Scale (modules / lines / theorems / audits) | Verification | Verify command | Result |
|---|---|---|---|---|---|---|
| [`catalysis-hopf-erk/`](../studies/catalysis-hopf-erk/) | [PDF](../studies/catalysis-hopf-erk/paper/main.pdf) · [中文](../studies/catalysis-hopf-erk/README.zh-CN.md) | [`CatalysisHopfERK/`](../lean/FormalChemResearch/CatalysisHopfERK/) | 69 / 5,258 / 239 / 237 | Full Lean Kernel | `lake build FormalChemResearch.CatalysisHopfERK.Main FormalChemResearch.CatalysisHopfERK.Audit` | Tristability and five positive steady states in the full ERK network: disproof of Conjecture 5.10 with sharp spectral/Hurwitz certificates |
| [`enzyme-crnt/`](../studies/enzyme-crnt/) | [PDF](../studies/enzyme-crnt/paper/main.pdf) · [中文](../studies/enzyme-crnt/README.zh-CN.md) | [`EnzymeCRNT/`](../lean/FormalChemResearch/EnzymeCRNT/) | 480 / 22,664 / 7,409 / 810 (44 axiom-free) | Full Lean Kernel | `lake build FormalChemResearch.EnzymeCRNT.Main FormalChemResearch.EnzymeCRNT.Audit` | Two open conjectures in enzymatic chemical reaction network theory resolved |
| [`lower-endotactic-persistence/`](../studies/lower-endotactic-persistence/) | [PDF](../studies/lower-endotactic-persistence/paper/main.pdf) · [中文](../studies/lower-endotactic-persistence/README.zh-CN.md) | [`LowerEndotacticPersistence/`](../lean/FormalChemResearch/LowerEndotacticPersistence/) | 21 / 2,245 / 108 / 108 | Full Lean Kernel | `lake build FormalChemResearch.LowerEndotacticPersistence.Main FormalChemResearch.LowerEndotacticPersistence.Audit` | Uniform persistence in arbitrary-dimension lower-endotactic reaction networks |

### `Electrochemistry` (2)

| Study | Paper · 中文 | Lean tree | Scale (modules / lines / theorems / audits) | Verification | Verify command | Result |
|---|---|---|---|---|---|---|
| [`electrocatalysis-limits/`](../studies/electrocatalysis-limits/) | [PDF](../studies/electrocatalysis-limits/paper/main.pdf) · [中文](../studies/electrocatalysis-limits/README.zh-CN.md) | [`ElectrocatalysisLimits/`](../lean/FormalChemResearch/ElectrocatalysisLimits/) | 48 / 18,442 / 911 / 197 | Full Lean Kernel | `lake build FormalChemResearch.ElectrocatalysisLimits.Main FormalChemResearch.ElectrocatalysisLimits.Audit` | Electrocatalysis 3-in-1 merged flagship (72 pages): strict static kinetic–thermodynamic limits, periodic/pulsed-driving envelopes, and parameter-free mechanism falsification from macroscopic polarization curves; includes study-scoped `tools/` |
| [`mlip-mechanism-faithfulness/`](../studies/mlip-mechanism-faithfulness/) | [PDF](../studies/mlip-mechanism-faithfulness/paper/main.pdf) · [中文](../studies/mlip-mechanism-faithfulness/README.zh-CN.md) | [`MLIPFaithfulness/`](../lean/FormalChemResearch/MLIPFaithfulness/) | 12 / 2,059 / 142 / 133 | Full Lean Kernel | `lake build FormalChemResearch.MLIPFaithfulness.Main FormalChemResearch.MLIPFaithfulness.Audit` | Machine-checked transfer bounds for MLIP potential-surface errors, saddle persistence, OER/HER ranking, and physical degree of rate control |

### `StatisticalMechanics` (2)

| Study | Paper · 中文 | Lean tree | Scale (modules / lines / theorems / audits) | Verification | Verify command | Result |
|---|---|---|---|---|---|---|
| [`fancher-horowitz-tur/`](../studies/fancher-horowitz-tur/) | [PDF](../studies/fancher-horowitz-tur/paper/main.pdf) · [中文](../studies/fancher-horowitz-tur/README.zh-CN.md) | [`FancherHorowitz/`](../lean/FormalChemResearch/FancherHorowitz/) | 141 / 27,072 / 1,282 / 349 | Full Lean Kernel | `lake build FormalChemResearch.FancherHorowitz.Main FormalChemResearch.FancherHorowitz.Audit` | Fancher–Horowitz A/B + Conjecture C merged flagship (41 pages): sharp rate-only thresholds and adjoint duality together with circulation minimax duality, all-$N$ binary cuts, and the complete five-state solution |
| [`refined-bmv-d3-m5/`](../studies/refined-bmv-d3-m5/) | [PDF](../studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](../studies/refined-bmv-d3-m5/README.zh-CN.md) | [`RefinedBMV/`](../lean/FormalChemResearch/RefinedBMV/) | 2,318 / 130,222 / 17,957 / 4,620 (156 axiom-free) | Full Lean Kernel | `lake build FormalChemResearch.RefinedBMV.Main FormalChemResearch.RefinedBMV.Audit` | Refined BMV lower-bound conjecture at $d=3, m=5$ for all $n \ge 1$ and the continuum limit |

### `Thermodynamics` (1)

| Study | Paper · 中文 | Lean tree | Scale (modules / lines / theorems / audits) | Verification | Verify command | Result |
|---|---|---|---|---|---|---|
| [`phase-eq-nrtl/`](../studies/phase-eq-nrtl/) | [PDF](../studies/phase-eq-nrtl/paper/main.pdf) · [中文](../studies/phase-eq-nrtl/README.zh-CN.md) | [`PhaseEqNRTL/`](../lean/FormalChemResearch/PhaseEqNRTL/) | 33 / 3,917 / 218 / 209 | Full Lean Kernel | `lake build FormalChemResearch.PhaseEqNRTL.Main FormalChemResearch.PhaseEqNRTL.Audit` | Sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy, with a kernel-verified closed-form criterion in tabulated parameters |

### `OrganicAndInorganic` (1)

| Study | Paper · 中文 | Lean tree | Scale (modules / lines / theorems / audits) | Verification | Verify command | Result |
|---|---|---|---|---|---|---|
| [`zz-unimodality-log-concavity/`](../studies/zz-unimodality-log-concavity/) | [PDF](../studies/zz-unimodality-log-concavity/paper/main.pdf) · [中文](../studies/zz-unimodality-log-concavity/README.zh-CN.md) | [`ZZUnimodality/`](../lean/FormalChemResearch/ZZUnimodality/) | 130 / 16,047 / 718 / 615 (23 axiom-free) | Full Lean Kernel | `lake build FormalChemResearch.ZZUnimodality.Main FormalChemResearch.ZZUnimodality.Audit` | Unbounded log-concavity failure and unconditional catacondensed unimodality for Clar polynomials |

---

## 2. Shared infrastructure and upstream audit (`lean/FormalChemResearch/`)

| Component | Path | Modules | Lines | Theorems | Axiom audits | Role |
|---|---|---:|---:|---:|---:|---|
| Root aggregator | [`FormalChemResearch.lean`](../lean/FormalChemResearch.lean) | 1 | 23 | 0 | 0 | Re-exports `UpstreamAudit`, `Common.Main`, and the 19 study `Main` modules |
| Upstream audit | [`UpstreamAudit.lean`](../lean/FormalChemResearch/UpstreamAudit.lean) | 1 | 29 | 0 | 14 | `#print axioms` audit of consumed `chemlib` and `FormalChem` declarations |
| Shared infrastructure | [`Common/`](../lean/FormalChemResearch/Common/) | 19 | 4,351 | 307 | 69 | Shared foundations, including the shared cluster proofs in [`Common/Clusters/`](../lean/FormalChemResearch/Common/Clusters/) |

The upstream stress test across all 19 studies and `Common/` (20 audit ledgers) confirmed **0**
mathematical or logical defects in the consumed upstream declarations; the upgrade to
`chemlib@v0.29.0` (`cffec9b3`) and `FormalChem@v0.6.3` (`f8c2089a`) required no upstream API fixes.

**Total (root + UpstreamAudit + Common + 19 study trees):** **6,823 modules / 931,552 lines /
54,545 theorems and lemmas / 15,155 axiom audits** (238 axiom-free, 14,917 standard only).

---

## 3. Historical v3 components (archived in `v3.2-legacy-archive`)

The former foundational `lean/Papers/` suites (8), classical comparator challenges
(`lean/ComparatorChallenges/`, 8), open targets (`lean/Conjectures/`), the vendored
`GACPersistence` proof base (`vendor/openai-math-persistence/`), and per-study standalone
`workspaces/` are not part of the v4.0.0 live tree. They are preserved losslessly in the immutable
tag **`v3.2-legacy-archive`** (`953dd5fb`); recover any path with
`git checkout v3.2-legacy-archive -- <path>`.

---

## Registries and verification

- Machine-readable study catalog: [`registry/studies.json`](../registry/studies.json) (schema v2, 19 studies).
- Formalization catalog: [`registry/formalization.yaml`](../registry/formalization.yaml) (schema v2, 21 entries: `upstream-audit`, `common`, and the 19 studies; 20 audit targets, 15,141 registered audit reports).
- Workspace and verifier inventory: [`registry/workspaces.json`](../registry/workspaces.json) (schema v2: single root library `FormalChemResearch`, 19 rooted verifiers, 3 external archives).
- Entry-point locks (19 `Main.lean` files): [`registry/statement_hashes.json`](../registry/statement_hashes.json).
- Repository checks: `python3 -B scripts/check_statement_hashes.py` and `python3 -B scripts/check_repo.py --skip-axioms`. The latter runs the v3 paper checks by default (19/19 `paper/formalchem-paper.sty` copies byte-identical to `templates/formalchem-paper.sty`, and 19/19 `paper/main.pdf` files with non-empty `Title` and a `FormalChem Collaboration` `Author` in `pdfinfo` metadata); `--require-v3-papers` is a compatibility no-op and `--skip-v3-papers` skips the check for debugging. Drop `--skip-axioms` to also run `scripts/verify_axioms.sh --all-registered`.
- Build and audit: `bash scripts/build_all.sh` (runs `scripts/verify_axioms.sh --all-registered`, then `lake --wfail -q --no-build build FormalChemResearch`); `python3 -B scripts/verify.py <slug> [--in-tree-only | --full-replay]`.
- Publication standard: [`templates/README.md`](../templates/README.md) documents `templates/formalchem-paper.sty` and `templates/formalchem_figstyle.py`. Supporting Python tools live under `studies/<slug>/tools/` in 3 studies (`electrocatalysis-limits` — including the absorbed `dynamic_electrocatalysis` and `mechanism_falsify` tools — `fancher-horowitz-tur`, and `mlip-mechanism-faithfulness`); there is no top-level `tools/` directory.
- Immutable archive tags: `v1.0-chemlib-v0.5.0-archive` (historical pre-`chemlib@v0.9.0` snapshot); `v2.0-pre-cleanup-archive` (complete pre-cleanup tree, including superseded exploratory workspaces and `paper_archive/` drafts; recover any path with `git checkout v2.0-pre-cleanup-archive -- <path>`); `v3.0-pre-overhaul-archive` (`cf85a86c`, pre-slim-down v3.0 tree preserving three archived heavy directories: `studies/morse8-global-optimality/evidence/morse8_data/orbits/`, `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/`, and `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/`; restore with `git checkout v3.0-pre-overhaul-archive -- <path> && git restore --staged <path>`); `v3.1-pre-consolidation-archive` (`e5212f93`, complete pre-consolidation snapshot of all 26 individual studies including the 7 study directories absorbed by the 5 unified flagship monographs; restore with `git checkout v3.1-pre-consolidation-archive -- studies/<slug>`); and `v3.2-legacy-archive` (`953dd5fb`, last v3 tree before the v4 native rewrite, including `lean/Papers/`, `lean/ComparatorChallenges/`, `lean/Conjectures/`, `vendor/openai-math-persistence/`, and all per-study `workspaces/` directories).
