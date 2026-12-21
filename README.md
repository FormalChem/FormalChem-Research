<div align="center">

# FormalChem-Research

**A consolidated, self-contained Lean 4 archive of formalized chemistry research — paper suites, frontier conjecture developments, and classical comparator challenges.**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.19.0" src="https://img.shields.io/badge/chemlib-v0.19.0-6f42c1?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md) — the English page is canonical; both front pages are maintained in the same commit.</sub>

</div>

---

## What this repository is

**FormalChem-Research** is a standalone, buildable archive that gathers the formalized research
output of the FormalChem project in one place: the per-paper formalization suites, the frontier
conjecture developments, and the minimal-import classical comparator challenges. It pins the same
toolchain and dependencies as the upstream platform. The root [`lakefile.toml`](lakefile.toml)
uses `srcDir = "lean"` (and `srcDir = "vendor/openai-math-persistence/lean"` for `GACPersistence`)
and declares four libraries that together cover **1,656 root-buildable Lean modules** —
`Conjectures` 1,511, `GACPersistence` 71, `Papers` 66, and `ComparatorChallenges` 8 — all of which
rebuild from a clean checkout at the repository root against a fixed `chemlib`/`mathlib` revision.
An additional 277 root-namespaced Stage 1–9 modules under [`lean/Conjectures/CoupledCluster/`](lean/Conjectures/CoupledCluster/)
are verified by [`evidence/CoupledCluster/scripts/verify_all.sh`](evidence/CoupledCluster/scripts/verify_all.sh),
and 18 standalone bare-module workspaces under [`workspaces/`](workspaces/) (**12,286 Lean files**)
are cataloged in [`registry/workspaces.json`](registry/workspaces.json) (see
[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md), [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md),
and [Repository layout and build scope](#repository-layout-and-build-scope)).

### Three layers

| Layer | Repository | Role |
|---|---|---|
| Core library | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | The strictly audited, human-gated foundation (dual-blind review); `v0.19.0` ships **193 modules**, **175 proved catalog entries**, **3,338 kernel-verified theorems**, and **12 `Chemlib.Foundations.Premises` declarations**. Everything else depends on it. |
| Platform | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | The open, high-throughput incubation platform where new chemistry is formalized on top of `chemlib@v0.19.0` and matured results feed back upstream; **362 proved entries** and **7,328 kernel-verified theorems** (the two core repositories together hold **537 proved entries / 10,666 theorems**), with [`COORDINATION.md`](https://github.com/FormalChem/FormalChem/blob/main/COORDINATION.md), **25 claimable open tasks** in [`roadmap/open_tasks.yaml`](https://github.com/FormalChem/FormalChem/blob/main/roadmap/open_tasks.yaml), and the built-in [`tools/worker/`](https://github.com/FormalChem/FormalChem/tree/main/tools/worker) CLI. |
| Research archive | **`FormalChem-Research`** (this repository) | A consolidated, citable snapshot of the project's research deliverables — paper suites, frontier conjecture developments, and comparator challenges — assembled as one self-contained Lean package (**31 research entries / 1,118 registered declarations**, pinned to `chemlib@v0.19.0`), alongside the independent PDE track [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE). |

The division mirrors `mathlib ↔ downstream projects` in the Lean ecosystem: `chemlib` is the slow,
audited base; `FormalChem` is the fast platform; this archive and `FormalChem-PDE` carry the
resulting research for building, reading, and citation. The public portal is
[`FormalChem/formalchem.github.io`](https://github.com/FormalChem/formalchem.github.io).

### Public portal

All **31 research entries** in this archive — 8 companion papers, 15 frontier conjectures, and 8
classical comparator challenges (23 `proved`, 8 `statement_audited`, carrying **1,118** registered
kernel-verified declarations) — together with the open-conjecture list in
[`lean/Conjectures/README.md`](lean/Conjectures/README.md), are published on the public portal
[`formalchem.github.io`](https://formalchem.github.io/) as a separate companion research archive.

### Version anchor

This archive pins [`lakefile.toml`](lakefile.toml) to
[`FormalChem/chemlib@v0.19.0`](https://github.com/FormalChem/chemlib/tree/v0.19.0) and Lean `v4.36.0`
so the archived conjectures and papers reproduce against the current audited core release. The
active core dual-repository stack
([`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) and
[`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)) shares this `chemlib@v0.19.0`
baseline; concurrent human and AI work follows
[`COORDINATION.md`](https://github.com/FormalChem/FormalChem/blob/main/COORDINATION.md) in
`FormalChem/FormalChem`, where tasks from
[`roadmap/open_tasks.yaml`](https://github.com/FormalChem/FormalChem/blob/main/roadmap/open_tasks.yaml)
are claimed by commenting on the corresponding open issue (`#102`–`#126`) or with the built-in
[`tools/worker/`](https://github.com/FormalChem/FormalChem/tree/main/tools/worker) CLI
(`uv tool install "git+https://github.com/FormalChem/FormalChem.git#subdirectory=tools/worker"`,
then `formalchem claim acquire TASK-01`).

---

## Status legend

Entries are labelled with the status their own directory documents, not a forecast:

- **`proved`** — the registered statements are kernel-verified with zero `sorry`, using standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **`statement_audited`** — the statement is formalized and independently reviewed as a faithful, still-open target; the proof is deliberately left open (`pending_proof`).
- **`staged`** — a frontier development that kernel-verifies a family of *stated* theorems or partial results, while the underlying general problem remains open in regimes documented in the directory.
- **`in-progress`** — an open-conjecture development carrying certified partial results together with exploratory numerical certificates and probes; the headline conjecture is not claimed proved.

---

## `lean/Papers/` — formalization suites (8)

Each suite archives a per-paper, zero-`sorry` formalization in-tree (compiled as the `Papers.*`
Lean library via `srcDir = "lean"`). See each directory's `README.md` for the full statement set
and status; historical working drafts live under `evidence/Papers/`.

| Suite | Topic |
|---|---|
| [`ComplexBalancedGAC/`](lean/Papers/ComplexBalancedGAC/) | Complex-Balanced Global Attractor Conjecture |
| [`DeficiencyTheory/`](lean/Papers/DeficiencyTheory/) | Deficiency Zero and Deficiency One Theorems |
| [`ElectrocatalysisHER_OER/`](lean/Papers/ElectrocatalysisHER_OER/) | HER / OER Electrocatalytic Microkinetics |
| [`ElectrocatalysisScalingWall/`](lean/Papers/ElectrocatalysisScalingWall/) | The Universal Scaling Wall for Four-Electron OER/ORR |
| [`FrumkinMultistationarity/`](lean/Papers/FrumkinMultistationarity/) | Frumkin/Temkin Lateral-Interaction Surface Networks |
| [`NH3SynthesisDeepTheory/`](lean/Papers/NH3SynthesisDeepTheory/) | Ammonia Synthesis Deep Theory |
| [`NH3SynthesisMechanisms/`](lean/Papers/NH3SynthesisMechanisms/) | Ammonia Synthesis Mechanisms |
| [`NonIdealCRNT/`](lean/Papers/NonIdealCRNT/) | Non-Ideal Complex-Balanced Networks |

---

## `lean/Conjectures/` & `workspaces/` — frontier conjecture work

### Registered conjecture-track entries

These are the catalog entries carried over from the platform: **14 with kernel-verified proofs or
disproofs of their registered statements, and 1 audited open statement.** Per-entry theorem counts
and full details live in [`lean/Conjectures/README.md`](lean/Conjectures/README.md).

| Entry | Domain | Status |
|---|---|---|
| [`UniversalIonization/`](lean/Conjectures/UniversalIonization/) | QuantumChemistry | `proved` (registered statements) — see also staged `Stage7/`, `Stage8*/` below |
| [`ElectrocatalysisGlobalLimits/`](lean/Conjectures/ElectrocatalysisGlobalLimits/) | Electrochemistry | `proved` |
| [`LowerEndotacticPersistence/`](lean/Conjectures/LowerEndotacticPersistence/) | Kinetics | `proved` |
| [`PerdewSunFx/`](lean/Conjectures/PerdewSunFx/) | QuantumChemistry | `proved` |
| [`LJ8GlobalMin/`](lean/Conjectures/LJ8GlobalMin/) | Structure | `proved` |
| [`BeIonization/`](lean/Conjectures/BeIonization/) | QuantumChemistry | `proved` |
| [`MullerQ2Atomic/`](lean/Conjectures/MullerQ2Atomic/) | QuantumChemistry | `proved` |
| [`MorseAnd2DLJ/`](lean/Conjectures/MorseAnd2DLJ/) | Structure | `proved` (registered + **100% unconditional $M_8(3.0)$** in `Morse8Lean/`) — see also `evidence/MorseAnd2DLJ/m8_engine/` below |
| [`CatalysisHopfERK/`](lean/Conjectures/CatalysisHopfERK/) | Kinetics | `proved` |
| [`PhaseEqThermo/`](lean/Conjectures/PhaseEqThermo/) | Thermodynamics | `proved` |
| [`FancherHorowitz/`](lean/Conjectures/FancherHorowitz/) | StatisticalMechanics | `proved` |
| [`Mohar/`](lean/Conjectures/Mohar/) | Structure | `proved` |
| [`ZZUnimodality/`](lean/Conjectures/ZZUnimodality/) | OrganicAndInorganic | `proved` |
| [`ComplexBalancedGAC.lean`](lean/Conjectures/ComplexBalancedGAC.lean) | Kinetics | `proved` (via the `lean/Papers/ComplexBalancedGAC` adapter) |
| [`SquareLatticeSAW.lean`](lean/Conjectures/SquareLatticeSAW.lean) | PolymerAndSoftMatter | `statement_audited` (hash-locked open target) |

### Frontier developments (extended)

Beyond the registered catalog, this archive carries the following frontier developments. These are
honest works in progress: the kernel-verified Lean modules prove exactly the theorems they state,
while the headline open problems remain open in the regimes documented in each directory.

| Development | Status | Summary |
|---|---|---|
| [`CoulombHKVRep/`](lean/Conjectures/CoulombHKVRep/) | `staged` | Quantitative Hohenberg–Kohn stability and Sobolev-domain $v$-representability for 3D Coulomb systems. Kernel-verified Lean 4 certificate suite (114 public declarations across 9 core modules, standard axioms only, `-DwarningAsError=true`), companion manuscript and pure-CPU numerical scripts. The continuum PDE pillars are formalized in a separate companion repository; general $N$-representable regimes remain open as classified in the directory. |
| [`RefinedBMV/`](lean/Conjectures/RefinedBMV/) | `in-progress` | Refined Bessis–Moussa–Villani lower-bound conjecture (Open Quantum Problems 40). Certified Lean 4 modules for structural and partial results — [`Phase6QmALT/`](lean/Conjectures/RefinedBMV/Phase6QmALT/), [`Phase6R1N1/`](lean/Conjectures/RefinedBMV/Phase6R1N1/), [`Phase7AsymptoticAndD3M5/`](lean/Conjectures/RefinedBMV/Phase7AsymptoticAndD3M5/) (11 modules on the $d=3$, $m=5$ affine reduction, the minimum at the lower endpoint, and the unconditional inequality under $\sigma \ge \mathrm{diag\ prod}$), and standalone [`workspaces/RefinedBMV/Phase7D3M5AllN/`](workspaces/RefinedBMV/Phase7D3M5AllN/) (5,100 modules, 36,844 declarations, standard axioms only, 42/42 boundary charts closed: **unconditional** $d=3, m=5$ complex Hermitian PSD proof for **every integer $n \ge 1$** and the **$m=5$ continuum limit**, exporting zero-hypothesis `quinticClaims`, `conjectureE_d3_all_n_5`, `conjectureL_d3_all_n_5`, `conjectureL_d3_5_all_n`, and `continuum_d3_m5`) — extensive pure-CPU exact certificates, and a detailed research report. General $(d,m)$ regimes beyond $d=3, m=5$ remain open. |
| [`CoupledCluster/`](lean/Conjectures/CoupledCluster/) | `proved` (registered statements) | The coupled-cluster development: 277 root-level `CC*.lean` modules of supporting work on real-molecule branch tracking and integral certificates (verified via [`evidence/CoupledCluster/scripts/verify_all.sh`](evidence/CoupledCluster/scripts/verify_all.sh)), the CCD complete-intersection classification in [`Stage10Closure/`](lean/Conjectures/CoupledCluster/Stage10Closure/) (33 production modules), the CCSD complete-intersection classification in [`Stage11CCSD/`](lean/Conjectures/CoupledCluster/Stage11CCSD/) (42 modules, whose `Audit.lean` prints the axiom base), and [`Stage12CCdeg/`](lean/Conjectures/CoupledCluster/Stage12CCdeg/) (17 root-buildable modules, 390 declarations, standard axioms only: CCSD graph root-count reduction, `CCdeg(3,3) = 3`, non-regularity at `(3,4)`, irreducible component counts `(1,1,1,2)`, the CCD `(4,4)` counterexample `2 ≠ 73` separating `naiveFultonCICCdeg` from `CCdeg`, the 150-identity integer plane `L ⊂ Z(4,10)`, and conditional bridges for the characteristic-0 $b=8$ $4060\times 4060$ Pfaffian slice certificate). The design-phase skeletons under [`workspaces/CoupledCluster/stage10_design/`](workspaces/CoupledCluster/stage10_design/) contain `sorry` placeholders by design and are not part of the verified closure. |
| [`workspaces/PerdewSunFx/SchurPSD/`](workspaces/PerdewSunFx/SchurPSD/) | `proved` | Exact-exchange tight-constant suite, comprising the 48-module standalone workspace under `SchurPSD/lean/` (34-module frozen baseline + 14-module continuous-analysis bridge), [`workspaces/PerdewSunFx/Stage7BridgeRepair/`](workspaces/PerdewSunFx/Stage7BridgeRepair/), and [`workspaces/PerdewSunFx/Stage7CClosure/`](workspaces/PerdewSunFx/Stage7CClosure/) (**5,237 Lean 4.36.0 modules** = 25 prerequisites + 5,212 Stage 7C modules, **122,460 audited declarations**, zero `sorry`/`native_decide`/`ofReduceBool`, standard axioms only): **100% unconditional** kernel-verified proof of $C < 1.09235112$, $C/2^{1/3} < 0.86699966 < 0.867$, and $F_x < 1.17390748 < 1.174$ (closing $99.660\%$ of the Lewin–Lieb–Seiringer-to-$C_1$ gap) across all **133/133 time bands**, **18,057/18,057 interior leaves**, **134/134 `TailChecks` slabs**, and **58 small-scale panels** (via direct nonpositivity + 80-bit signed radial evaluation / variable-order Lobatto panels with cutoff `64`), extended unconditionally in `TraceClass.lean` and `UnconditionalTraceClass.lean` to every finite-rank (`FiniteRankRDM N`), countable-rank (`CountableRankRDM`), trace-class (`TraceClassRDM`), and compact or trace-class positive self-adjoint $0 \le T \le 1$ operator on $L^2(\mathbb{R}^3,\mathbb{C})$. Separately, the non-Lean directed-rounding C++17/`Arb` search record places the single-spin bound at $C \le 1.0922910773$ ($C/2^{1/3} \le 0.8669520026$, $F_x \le 1.173843$). Sharp attainment at the Lane–Emden $n=3$ constant $C_1 \approx 1.0918172$, the pointwise local SCAN inequality $F_x(\mathbf{r}) \le 1.174$, and the many-body indirect Coulomb Lieb–Oxford constant remain open. |
| [`MorseAnd2DLJ/Morse8Lean/`](lean/Conjectures/MorseAnd2DLJ/Morse8Lean/) | `proved` | **100% unconditional Lean 4.36.0 proof** of global optimality and uniqueness modulo $\mathrm{E}(3) \times S_8$ for the three-dimensional untruncated eight-particle Morse cluster $M_8(3.0)$ (`Morse8.unique_unconditional`, $D_{2d}$ snub disphenoid `Morse8.criticalPoint`, $E_8 < -22.04290079$, verified across **9,280 modules** [86 core + 9,194 generated], **2,253,101 kernel declarations**, **336,127 exported theorems**, **2,300,620 transitive dependencies**, **40/40** seven-point graphs for `seven_floor`, **436/436** eight-point weak-pair graphs [425 direct + 10 high-degree + 1 localized candidate `graph_390`], **56,426** quadratic certificates [$55{,}908$ of $57\times 57$ + $518$ of $43\times 43$], **54,737** symmetry reuses, 32-slice integrated Hessian certificate on $R = 15/512$, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`native_decide`/`ofReduceBool`/`unsafe`/`partial`, audited in [`phase15_kernel.log`](evidence/MorseAnd2DLJ/logs/phase15_kernel.log); git archives the 83 hand-written core modules, generators, 388 JSON summaries, and audit logs while full 9,280-module regeneration requires the external `morse3d` archive via `verify.py --archives ... --clusters ...`; companion manuscript [`manuscripts/morse8-global-optimality-arxiv/main.pdf`](manuscripts/morse8-global-optimality-arxiv/main.pdf)). Unconditional global optimality for $M_8(6.0)$ and the exact $\rho_c \in (3,6)$ crossover remain open. |
| [`evidence/MorseAnd2DLJ/m8_engine/`](evidence/MorseAnd2DLJ/m8_engine/) | supporting | Verification engine (separation / census / SDP / branch-and-bound, with Lean soundness kernels) backing the Morse and 2D Lennard-Jones global-minimum work. |
| [`UniversalIonization/Stage7/`, `Stage8*/`](lean/Conjectures/UniversalIonization/) | `staged` | Progress toward the still-open atomic ionization bound $N_c(Z) \le Z+1$. [`Stage8Sublinear67/`](lean/Conjectures/UniversalIonization/Stage8Sublinear67/) carries an explicit certified sublinear exclusion $N > Z + 180\,Z^{8/9}$; the general bound for all $Z$ is open. |

### Ported flagship results (root-buildable)

| Result | Status | Summary |
|---|---|---|
| [`LJCrystallization/`](lean/Conjectures/LJCrystallization/) | `proved` | Two-dimensional untruncated physical $(12,6)$ Lennard-Jones crystallization with a closed-form 1D companion. 33 production Lean 4 modules (26,728 lines), 1,488 public theorems, 10/10 unconditional top-level signatures, standard axioms only, `-DwarningAsError=true`, zero `ofReduceBool`. |
| [`LJCrystallization/Stage5SurfaceEnergy/`](lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/) | `proved` | Six modules giving exact-shell $O(\sqrt{N})$ lower bounds for the surface energy of finite patches of the optimal triangular lattice: $E_{\mathrm{LJ}}(T) - N e_{\mathrm{LJ}} \ge 3.9053398016173\sqrt{N} - 0.52322$ for every finite $T$ in the fixed lattice, sharp at $N=1$ to $3.68\times10^{-6}$. The audit record fixes `"off_lattice": false`; no off-lattice or three-dimensional statement is made. |
| [`UniversalIonization/Stage9Unconditional67/`](lean/Conjectures/UniversalIonization/Stage9Unconditional67/) | `proved` | Fifteen modules proving $N_c(Z) \le Z + 160\,Z^{6/7}$ for every integer $Z \ge 1$ with no analytic hypothesis: the headline declaration takes only `Z : ℕ` and `1 ≤ Z`, and the axiom union over its transitive closure is exactly `propext`, `Classical.choice` and `Quot.sound`. |
| [`CoupledCluster/Stage11CCSD/`](lean/Conjectures/CoupledCluster/Stage11CCSD/) | `proved` | Forty-two modules settling, for every $3 \le d \le v$ over every algebraically closed field of characteristic zero, that the CCSD truncated cluster variety is a complete intersection exactly at $(3,3)$, $(3,4)$, $(3,5)$ and $(4,4)$, with two integral rank certificates for the five-electron fibre matrix. |
| [`EnzymeCRNT/`](lean/Conjectures/EnzymeCRNT/) | `proved` | Settles Joshi–Nguyen Conjecture 9.1 and Vassena Conjecture 3.1 in enzymatic CRNT. 85 proof modules (267,980 lines), zero custom axioms, axiom closure `{propext, Classical.choice, Quot.sound}`. |
| [`ZZUnimodality/UnconditionalCatacondensed/`](lean/Conjectures/ZZUnimodality/UnconditionalCatacondensed/) | `proved` | Unconditional weak unimodality of the Clar (Zhang–Zhang) covering polynomial for every catacondensed benzenoid system (`catacondensed_zzPoly_unimodal_unconditional`, zero size cap, zero hypotheses). 95 root-buildable Lean 4.36.0 modules (1,713 audited kernel constants out of 1,745 under `Conjectures.ZZUnimodality.Main`, standard axioms only), discharging both previously open frozen hypotheses (`BlockEnclosureCertificateHolds` across all 18 panels / 9,727 cells and `LVZGeneralTheorem56`). Unimodality for general pericondensed benzenoids remains open. |
| [`FancherHorowitz/FixedWDAndSI1/`](lean/Conjectures/FancherHorowitz/FixedWDAndSI1/) | `proved` | Fixed-$(W,d)$ structural theorems and kernel-checked SI-1 dominance certificates extending `FancherHorowitz/`: 15 root-buildable Lean 4.36.0 files (barrel `FixedWDAndSI1.lean`, 13 modules, and `Audit.lean`; 1,263 lines, 94 source-level public theorems, 17 private helper theorems, 59 public definitions, standard axioms only via `Lean.collectAxioms`, zero `native_decide`). Proves Gibbs multiset-class decomposition (`F_vec_eq_sum_classMass`), non-vertexhood of $|C| \ge 2$ classes (`not_mem_extremePoints_of_class_card_ge_two`, `not_isVertex_of_class_card_ge_two`), log-linear ray face-average limits (`tendsto_F_vec_faceAverage`, `faceAverage_mem_convexHull_of_one_class`), the classwise gate and unconditional $\mathcal{U}=\mathcal{F} \implies \mathrm{C}$ (`conjectureC_of_classwise_mod_const`, `conjectureC_of_all_unique`), exact per-root dominance vs.\ multiset exposure equivalence (`strict_family_iff_per_root`, `isDominant_iff_exposed`), and 642/642 kernel-checked per-root SI-1 certificates across five graphs (`perRootSI1_642`). General fixed-$(W,d)$ Conjecture C for $N \ge 5$ and SI Theorem 1 for general $N \ge 6$ remain open. |

---

## `lean/ComparatorChallenges/` — classical comparator statements (8)

Minimal-import classical statements an external reader can re-prove without `chemlib`: **1 proved,
7 statement-audited.** See [`lean/ComparatorChallenges/README.md`](lean/ComparatorChallenges/README.md).

---

## `manuscripts/` — arXiv-ready manuscripts (21)

[`manuscripts/`](manuscripts/) holds a compiled manuscript for each frontier conjecture development above:
**21 PDFs, 437 pages in total**, each paired with its LaTeX sources (`main.tex`, bibliography,
figure sources or plot data) and a standalone Chinese deep-dive guide (`README.zh-CN.md`) in the
same directory. Every package builds on its own with `tectonic` and carries no TeX build
intermediates. This is the typeset output, not the Lean layer — the formalization suites live in
`lean/Papers/`, `lean/Conjectures/`, and `workspaces/`.

The 21 manuscripts are organized below into four curated tiers by scientific scope and formalization
completeness. Full per-manuscript scope boundaries, Lean module links, and rebuild instructions live
in [`manuscripts/README.md`](manuscripts/README.md).

### Tier 1 — Flagship Breakthroughs (2 manuscripts, 56 pages)

| # | Manuscript | Pages | Scientific highlight |
|---|---|---:|---|
| 1 | [Exact Zero-Gap Crystallization for the 2D Untruncated Lennard–Jones (12,6) Potential](manuscripts/lj2d-crystallization-arxiv/main.pdf) · [中文解读](manuscripts/lj2d-crystallization-arxiv/README.zh-CN.md) | 37 | Pure Lean 4.36.0 kernel proof (zero external numerical oracles) of unconditional strict periodic uniqueness at $a^\star A_2$ and finite-$N$ local, statistical, and empirical Palm crystallization, extending Colbrook's independent bulk-energy breakthrough. |
| 2 | [Global Perdew–Sun Exact-Exchange Bounds ($F_x < 1.174$, $C/2^{1/3} < 0.867$)](manuscripts/perdew-sun-exact-exchange-arxiv/main.pdf) · [中文解读](manuscripts/perdew-sun-exact-exchange-arxiv/README.zh-CN.md) | 19 | Unconditional 5,237-module pure Lean 4.36.0 kernel proof of $C < 1.09235112$ ($C/2^{1/3} < 0.867 \implies F_x < 1.174$) across all finite-rank, countable-rank, trace-class, and compact 1-RDMs $0 \le T \le 1$ (benchmarked against Ye Li's Dec 2026 `arXiv:2612.19596v2` preprint). |

### Tier 2 — Major Resolutions and Foundational Advances (5 manuscripts, 129 pages)

| # | Manuscript | Pages | Scientific highlight |
|---|---|---:|---|
| 3 | [Uniform Persistence of Bounded Trajectories in Arbitrary-Dimension Lower-Endotactic Reaction Networks](manuscripts/lower-endotactic-persistence-arxiv/main.pdf) · [中文解读](manuscripts/lower-endotactic-persistence-arxiv/README.zh-CN.md) | 21 | Uniform species persistence bounds in every dimension $d \ge 1$ under an a priori trajectory bound, paired with a seven-reaction finite-time blow-up example showing the bound is necessary. |
| 4 | [Resolution of Mohar's Median Eigenvalue Conjecture and Quantitative Spectral Gaps](manuscripts/mohar-median-eigenvalues-arxiv/main.pdf) · [中文解读](manuscripts/mohar-median-eigenvalues-arxiv/README.zh-CN.md) | 19 | Proves $|\lambda_h|,|\lambda_\ell| \le \sqrt{d-1}$ for every graph of maximum degree $\le d$ ($d \ge 2$), refutes the average-degree variant, and establishes quantitative spectral gaps ($d=11$ conditional on no projective plane of order 10). |
| 5 | [Quantitative Hohenberg–Kohn Inversion for 3D Coulomb Systems](manuscripts/coulomb-hk-vrep-arxiv/main.pdf) · [中文解读](manuscripts/coulomb-hk-vrep-arxiv/README.zh-CN.md) | 60 | Essential-spectrum response theory, global ensemble $v$-representability on $\mathbb{T}^3$, and a pure-state diffeomorphism for interacting two-electron singlets (analytic continuum PDE core with staged Lean certificate suite). |
| 6 | [Machine-Checked Resolutions of Two Open Conjectures in Enzymatic CRNT](manuscripts/enzyme-crnt-arxiv/main.pdf) · [中文解读](manuscripts/enzyme-crnt-arxiv/README.zh-CN.md) | 13 | Complete kernel-checked proofs of Joshi–Nguyen Conjecture 9.1 for arbitrary cycle lengths and Vassena Conjecture 3.1 over the full unconstrained 16-parameter dual futile cycle. |
| 7 | [Unconditional Refined BMV Lower-Bound Conjecture at $d=3, m=5$ for All $n \ge 1$](manuscripts/refined-bmv-d3-m5-all-n-arxiv/main.pdf) · [中文解读](manuscripts/refined-bmv-d3-m5-all-n-arxiv/README.zh-CN.md) | 16 | Unconditional 5,100-module Lean 4.36.0 proof of the refined BMV lower bound for $d=3, m=5$ across every order $n \ge 1$ and the quintic continuum limit for all $3\times 3$ Hermitian/PSD pairs. |

### Tier 3 — Significant Advances and General Methods (9 manuscripts, 164 pages)

| # | Manuscript | Pages | Scientific highlight |
|---|---|---:|---|
| 8 | [The Müller Lower-Bound Conjecture Fails for Physical Spin $q = 2$](manuscripts/muller-q2-atomic-arxiv/main.pdf) · [中文解读](manuscripts/muller-q2-atomic-arxiv/README.zh-CN.md) | 22 | Explicit Neon-like single-nucleus counterexample for all $Z \ge 933\,035\,176\,847$, two-sided continuum disproof of CHF, and sharp exponent $\alpha_c = 1/2$ (analytic continuum operator chain with kernel-checked finite-dimensional layer). |
| 9 | [Global Optimality and Uniqueness of the 8-Particle 3D Morse Cluster at $\rho = 3$](manuscripts/morse8-global-optimality-arxiv/main.pdf) · [中文解读](manuscripts/morse8-global-optimality-arxiv/README.zh-CN.md) | 24 | Unconditional 9,280-module pure-kernel proof of uniqueness of the $D_{2d}$ snub disphenoid via 56,426 quadratic certificates (full regeneration requires the external `morse3d` archive). |
| 10 | [Complete Intersection Classification of the CCD Truncated Cluster Variety](manuscripts/coupled-cluster-ccd-classification-arxiv/main.pdf) · [中文解读](manuscripts/coupled-cluster-ccd-classification-arxiv/README.zh-CN.md) | 17 | Exact complete-intersection classification of $Z(d,v)$ for all $4 \le d \le v$, unconditional $Z(4,11)$ with Fulton–Segre delta sum $93\cdot 2^{35}-1$, quartic CCSD bifurcation boundary, and five-electron boundary where $Z(5,11)$ is reducible over characteristic zero and non-equidimensional over $\mathbb{C}$ (dimensions $80,80,79$). |
| 11 | [Sharp Thresholds and Adjoint Trilinear Duality for Fancher–Horowitz Response Conjectures](manuscripts/fancher-horowitz-tur-arxiv/main.pdf) · [中文解读](manuscripts/fancher-horowitz-tur-arxiv/README.zh-CN.md) | 19 | Proves rate-only conjectures for $N \le 4$ and $K_4$-minor-free graphs, refutes them for $N \ge 5$, and adds fixed-$(W,d)$ structural theorems plus 642/642 kernel-checked per-root SI-1 certificates. |
| 12 | [Unconditional Asymptotic Neutrality $N_c(Z) \le Z + 160\,Z^{6/7}$](manuscripts/universal-ionization-67-arxiv/main.pdf) · [中文解读](manuscripts/universal-ionization-67-arxiv/README.zh-CN.md) | 14 | Zero-hypothesis Lean 4 proof of $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$ under standard axioms only. |
| 13 | [Tristability and Five Positive Steady States in the Full ERK Phosphorylation Network](manuscripts/catalysis-hopf-erk-arxiv/main.pdf) · [中文解读](manuscripts/catalysis-hopf-erk-arxiv/README.zh-CN.md) | 16 | Refutes Obatake–Shiu–Tang–Torres Conjecture 5.10 with an explicit $(5,3)$ tristable witness and proves exact $(5,3)$ and $k_{\mathrm{on}}=0$ $(3,2)$ maxima. |
| 14 | [Unbounded Failure of Log-Concavity and Catacondensed Unimodality for Clar Cover Polynomials](manuscripts/zz-unimodality-log-concavity-arxiv/main.pdf) · [中文解读](manuscripts/zz-unimodality-log-concavity-arxiv/README.zh-CN.md) | 15 | Proves unbounded log-concavity failure on a comb family alongside unconditional kernel-verified weak unimodality for every catacondensed benzenoid system (pericondensed systems remain open). |
| 15 | [Complete Intersection Classification of the CCSD Truncated Cluster Variety](manuscripts/ccsd-complete-intersection-arxiv/main.pdf) · [中文解读](manuscripts/ccsd-complete-intersection-arxiv/README.zh-CN.md) | 18 | Classifies $Z_{\mathrm{CCSD}}(d,v)$ over every algebraically closed field of characteristic zero as a complete intersection exactly for $(3,3),(3,4),(3,5),(4,4)$, with two integral $60\times 60$ five-electron fibre-rank certificates. |
| 16 | [Strict Global Kinetic–Thermodynamic Limits in Multi-Step Electrocatalysis](manuscripts/electrocatalysis-limits-arxiv/main.pdf) · [中文解读](manuscripts/electrocatalysis-limits-arxiv/README.zh-CN.md) | 19 | Sabatier/scaling ceilings, a unicyclic Tafel-curvature no-go theorem with a kernel-verified parallel two-cycle escape witness at $\eta_0 = \ln 64$, and a 7-step CO₂RR/HER selectivity ceiling (ideal kinetics). |

### Tier 4 — Specialized Results and Rigorous Benchmarks (5 manuscripts, 88 pages)

| # | Manuscript | Pages | Scientific highlight |
|---|---|---:|---|
| 17 | [An Improved Rigorous Ionization Bound for Beryllium ($N_c(4) \le 6$)](manuscripts/be-ionization-arxiv/main.pdf) · [中文解读](manuscripts/be-ionization-arxiv/README.zh-CN.md) | 24 | Tightens Lieb's 1984 bound from $8$ to $N_c(4) \le 6$ via an $N$-uniform constant-screen proof with a $+49/200$ Ha margin (Lean theorems verified relative to an analytically proved five-field spectral interface). |
| 18 | [Exact Global Optimality and Uniqueness of the 8-Particle 3D Lennard–Jones Cluster](manuscripts/lj8-global-optimality-arxiv/main.pdf) · [中文解读](manuscripts/lj8-global-optimality-arxiv/README.zh-CN.md) | 18 | Establishes unique global optimality of the $C_s$ capped pentagonal bipyramid with energy width $9.31\times 10^{-46}$ via Lean abstract implication plus solver-free exact-rational replay. |
| 19 | [Rigorous Global Optimality of 2D Untruncated Lennard–Jones Clusters ($N = 5, 6, 7$)](manuscripts/lj2d-clusters-and-morse-arxiv/main.pdf) · [中文解读](manuscripts/lj2d-clusters-and-morse-arxiv/README.zh-CN.md) | 12 | Exact global optimality and uniqueness modulo $\mathrm{E}(2)\times S_N$ for planar untruncated $(12,6)$ clusters at $N=5,6,7$ via exact spectral Gram relaxations. |
| 20 | [Shell-Resolved $O(\sqrt{N})$ Surface-Energy Lower Bounds for 2D Lennard–Jones Lattice Patches](manuscripts/lj2d-surface-energy-arxiv/main.pdf) · [中文解读](manuscripts/lj2d-surface-energy-arxiv/README.zh-CN.md) | 19 | Pure-kernel lower bound $E_{\mathrm{LJ}}(T) - N e_{\mathrm{LJ}} \ge 3.9053398016173\sqrt{N} - 0.52322$ on the fixed triangular lattice $a^\star\mathfrak{T}$ (`"off_lattice": false`; off-lattice rigidity remains open). |
| 21 | [Machine-Verified Strict Convexity Criterion for the $n$-Component NRTL Gibbs Energy](manuscripts/phase-eq-nrtl-arxiv/main.pdf) · [中文解读](manuscripts/phase-eq-nrtl-arxiv/README.zh-CN.md) | 15 | Explicit closed-form $O(n^2)$ sufficient criterion ruling out phase splits for any $n$, paired with a kernel-checked ternary witness showing non-necessity. |

For complete scope disclosures, exact Lean directory pointers, status labels, and `tectonic` build commands, see [`manuscripts/README.md`](manuscripts/README.md).

---

## `vendor/`

[`vendor/openai-math-persistence/`](vendor/openai-math-persistence/) is a read-only, Apache-2.0
bounded-persistence proof base used by a subset of the conjecture work. It builds as the
`GACPersistence` library. Prior-art for the complex-balanced global attractor conjecture,
including [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) (MIT), is acknowledged in the
relevant directory READMEs; nothing in this archive reproduces or depends on that work.

---

## Repository layout and build scope

Toolchain: **Lean `v4.36.0`**, **Mathlib `v4.36.0`** (`fc4f59e5`), **`chemlib@v0.19.0`** (`edecf69b`),
pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

The repository is organized into eight top-level layers — [`lean/`](lean/), [`workspaces/`](workspaces/),
[`manuscripts/`](manuscripts/), [`evidence/`](evidence/), [`registry/`](registry/), [`scripts/`](scripts/),
[`docs/`](docs/), and [`vendor/`](vendor/) — eliminating case-insensitive filesystem collisions
while keeping every Lean module name and all 19 statement SHA-256 digests unchanged. See
[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) for the full design rationale.

The root [`lakefile.toml`](lakefile.toml) sets `srcDir = "lean"` for `Papers`, `Conjectures`, and
`ComparatorChallenges`, declares four libraries (`GACPersistence`, `Papers`, `Conjectures`,
`ComparatorChallenges`), and sets `defaultTargets = []`, so a bare `lake build` builds nothing.
Build an explicit module or library, or run [`scripts/build_all.sh`](scripts/build_all.sh).

### Buildable directly from the root `lakefile.toml` (1,656 modules)

| Library | Source path | Modules |
|---|---|---|
| `GACPersistence` | [`vendor/openai-math-persistence/lean`](vendor/openai-math-persistence/) | 71 vendored persistence modules |
| `Papers.*` | [`lean/Papers/`](lean/Papers/) | 66 modules across all eight paper suites |
| `Conjectures.*` | [`lean/Conjectures/`](lean/Conjectures/) | 1,511 modules: the registered conjecture entries; `CoulombHKVRep.*`; `EnzymeCRNT.*`; `LJCrystallization.*` (including `Stage5SurfaceEnergy.*`); `RefinedBMV.Phase6R1N1.*`; `RefinedBMV.Phase6QmALT.*`; `RefinedBMV.Phase7AsymptoticAndD3M5.*`; `UniversalIonization.*` (including `Stage7`, `Stage8Sublinear67` and `Stage9Unconditional67`); `CoupledCluster.Stage10Closure.*`; `CoupledCluster.Stage11CCSD.*`; `CoupledCluster.Stage12CCdeg.*`; `MorseAnd2DLJ.*` |
| `ComparatorChallenges.*` | [`lean/ComparatorChallenges/`](lean/ComparatorChallenges/) | 8 classical comparator challenges |

The `Conjectures` entry in [`lakefile.toml`](lakefile.toml) enumerates these subtrees explicitly, so
`lake build Conjectures` compiles exactly them. The 277 top-level Stage 1–9 modules under
[`lean/Conjectures/CoupledCluster/`](lean/Conjectures/CoupledCluster/) (`CC*.lean`) are built and
audited separately via [`evidence/CoupledCluster/scripts/verify_all.sh`](evidence/CoupledCluster/scripts/verify_all.sh).

### Standalone workspaces (`workspaces/`, not part of the root Lake build)

Self-contained Lean developments with bare (unprefixed) module tops live under [`workspaces/`](workspaces/)
and are cataloged in [`registry/workspaces.json`](registry/workspaces.json). They compile with
isolated `LEAN_PATH`s rather than through the root `lakefile.toml`:

| Workspace | Entry command (from repository root) |
|---|---|
| [`workspaces/PerdewSunFx/Stage7CClosure/`](workspaces/PerdewSunFx/Stage7CClosure/) | `PYTHONDONTWRITEBYTECODE=1 python3 -B workspaces/PerdewSunFx/Stage7CClosure/verify.py .lake/packages` (5,237 modules = 25 prerequisites + 5,212 Stage 7C modules, 122,460 audited declarations, standard axioms only) |
| [`workspaces/PerdewSunFx/SchurPSD/`](workspaces/PerdewSunFx/SchurPSD/) | `bash workspaces/PerdewSunFx/SchurPSD/lean/verify_all.sh --log .lake/schur-audit.log` (48-module workspace; plus `verify_stage6_bridge.sh` and `verify_stage6_cert.sh`) |
| [`workspaces/PerdewSunFx/Stage7BridgeRepair/`](workspaces/PerdewSunFx/Stage7BridgeRepair/) | `PYTHONDONTWRITEBYTECODE=1 python3 -B workspaces/PerdewSunFx/Stage7BridgeRepair/replay_record.py evidence/PerdewSunFx/SchurPSD/stage6_track_6a_break_0867/record_cert_0867.json` |
| [`workspaces/RefinedBMV/Phase7D3M5AllN/`](workspaces/RefinedBMV/Phase7D3M5AllN/) | `PYTHONDONTWRITEBYTECODE=1 python3 -B workspaces/RefinedBMV/Phase7D3M5AllN/verify.py .lake/packages` (5,100 modules, 36,844 declarations, 42/42 boundary charts closed; isolated `LEAN_PATH` separate from `workspaces/RefinedBMV/lean*`) |
| [`workspaces/RefinedBMV/`](workspaces/RefinedBMV/) (`lean/` … `lean_phase5_r5/`) | `PYTHONDONTWRITEBYTECODE=1 python3 -B workspaces/RefinedBMV/verify.py {core,r3,r5-sample,r5,alln}` (unified runner for the `lean*` workspaces; individual `verify.sh` commands also listed in [`registry/workspaces.json`](registry/workspaces.json)) |
| [`workspaces/RefinedBMV/phase4a_design/`](workspaces/RefinedBMV/phase4a_design/), [`phase5_design/`](workspaces/RefinedBMV/phase5_design/) | Design prototypes (`bash workspaces/RefinedBMV/phase4a_design/run_lean.sh PackedIdentity`) and source-only probes |
| [`workspaces/CoupledCluster/stage10_design/`](workspaces/CoupledCluster/stage10_design/) | Design-only skeletons (`lean_skeletons/`, containing intentional `sorry` placeholders) |

---

## Build and verify

All repository-level verification scripts are bundled in [`scripts/`](scripts/). Full step-by-step
instructions (including heavy rooted verifiers and external-archive disclosures) live in
[`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md).

```bash
# 1. Fetch pinned dependencies (optional: fetch prebuilt mathlib oleans if available).
lake exe cache get

# 2. Verify all 19 statement-lock SHA-256 digests (Python stdlib only).
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py

# 3. Run repository structural checks (registries, case collisions, relative links, PDFs).
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms

# 4. Build all four root Lake libraries (or a single module with `lake build <Module>`).
bash scripts/build_all.sh

# 5. Run live Lean axiom audit over all 1,118 registered declarations.
scripts/verify_axioms.sh --all-registered
```

On every push to `main` and every pull request targeting `main`, CI
([`.github/workflows/ci.yml`](.github/workflows/ci.yml), Python 3.12 with `pyyaml`) runs
`python3 -B scripts/check_statement_hashes.py` and
`python3 -B scripts/check_repo.py --skip-axioms`. These checks verify the 19 statement-lock
digests, the registry-referenced paths for all 31 catalog entries and the standalone workspaces,
the 21 manuscript PDFs with no TeX intermediates, case collisions, relative links, and the Lake
`srcDir` entries; the live axiom audit remains a separate local step.

Key registries, scripts, and records:

1. **Architecture & reproducibility** — [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) and [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md).
2. **Executable verification scripts** — [`scripts/check_statement_hashes.py`](scripts/check_statement_hashes.py), [`scripts/check_repo.py`](scripts/check_repo.py), [`scripts/verify_axioms.sh`](scripts/verify_axioms.sh), [`scripts/build_all.sh`](scripts/build_all.sh), and [`scripts/build_queue.sh`](scripts/build_queue.sh).
3. **Machine-readable registries** — [`registry/formalization.yaml`](registry/formalization.yaml) (31 cataloged entries), [`registry/workspaces.json`](registry/workspaces.json) (root libraries, standalone workspaces, rooted verifiers, and external archives), and [`registry/statement_hashes.json`](registry/statement_hashes.json) (19 hash-locked statement files).
4. **Frozen audit archive** — [`docs/AUDIT_ARCHIVE.md`](docs/AUDIT_ARCHIVE.md) preserves the read-only dual-blind semantic-audit records for the proved entries.

---

## License

Apache-2.0 — see [`LICENSE`](LICENSE). Vendored third-party code under `vendor/` retains its own
upstream license as noted in that directory.

