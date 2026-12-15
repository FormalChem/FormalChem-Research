<div align="center">

# FormalChem-Research

**A consolidated, self-contained Lean 4 archive of formalized chemistry research — paper suites, frontier conjecture developments, and classical comparator challenges.**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.5.0" src="https://img.shields.io/badge/chemlib-v0.5.0-6f42c1?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md) — the English page is canonical; both front pages are maintained in the same commit.</sub>

</div>

---

## What this repository is

**FormalChem-Research** is a standalone, buildable archive that gathers the formalized research
output of the FormalChem project in one place: the per-paper formalization suites, the frontier
conjecture developments, and the minimal-import classical comparator challenges. It pins the same
toolchain and dependencies as the upstream platform, so every module here can be rebuilt from a
clean checkout against a fixed `chemlib`/`mathlib` revision.

### Three layers

| Layer | Repository | Role |
|---|---|---|
| Core library | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | The strictly audited, human-gated foundation (dual-blind review). Everything else depends on it. |
| Platform | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | The open, high-throughput incubation platform where new chemistry is formalized on top of `chemlib`, and matured results feed back upstream. |
| Research archive | **`FormalChem-Research`** (this repository) | A consolidated, citable snapshot of the project's research deliverables — paper suites, frontier conjecture developments, and comparator challenges — assembled as one self-contained Lean package. |

The division mirrors `mathlib ↔ downstream projects` in the Lean ecosystem: `chemlib` is the slow,
audited base; `FormalChem` is the fast platform; this archive is where the resulting research is
kept together for building, reading, and citation.

---

## Status legend

Entries are labelled with the status their own directory documents, not a forecast:

- **`proved`** — the registered statements are kernel-verified with zero `sorry`, using standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **`statement_audited`** — the statement is formalized and independently reviewed as a faithful, still-open target; the proof is deliberately left open (`pending_proof`).
- **`staged`** — a frontier development that kernel-verifies a family of *stated* theorems or partial results, while the underlying general problem remains open in regimes documented in the directory.
- **`in-progress`** — an open-conjecture development carrying certified partial results together with exploratory numerical certificates and probes; the headline conjecture is not claimed proved.

---

## `Papers/` — formalization suites (8)

Each suite archives a per-paper, zero-`sorry` formalization in-tree, with its manuscript and
alignment notes. See each directory's `README.md` for the full statement set and status.

| Suite | Topic |
|---|---|
| [`ComplexBalancedGAC/`](Papers/ComplexBalancedGAC/) | Complex-Balanced Global Attractor Conjecture |
| [`DeficiencyTheory/`](Papers/DeficiencyTheory/) | Deficiency Zero and Deficiency One Theorems |
| [`ElectrocatalysisHER_OER/`](Papers/ElectrocatalysisHER_OER/) | HER / OER Electrocatalytic Microkinetics |
| [`ElectrocatalysisScalingWall/`](Papers/ElectrocatalysisScalingWall/) | The Universal Scaling Wall for Four-Electron OER/ORR |
| [`FrumkinMultistationarity/`](Papers/FrumkinMultistationarity/) | Frumkin/Temkin Lateral-Interaction Surface Networks |
| [`NH3SynthesisDeepTheory/`](Papers/NH3SynthesisDeepTheory/) | Ammonia Synthesis Deep Theory |
| [`NH3SynthesisMechanisms/`](Papers/NH3SynthesisMechanisms/) | Ammonia Synthesis Mechanisms |
| [`NonIdealCRNT/`](Papers/NonIdealCRNT/) | Non-Ideal Complex-Balanced Networks |

---

## `Conjectures/` — frontier conjecture work

### Registered conjecture-track entries

These are the catalog entries carried over from the platform: **14 with kernel-verified proofs or
disproofs of their registered statements, and 1 audited open statement.** Per-entry theorem counts
and full details live in [`Conjectures/README.md`](Conjectures/README.md).

| Entry | Domain | Status |
|---|---|---|
| [`UniversalIonization/`](Conjectures/UniversalIonization/) | QuantumChemistry | `proved` (registered statements) — see also staged `Stage7/`, `Stage8*/` below |
| [`ElectrocatalysisGlobalLimits/`](Conjectures/ElectrocatalysisGlobalLimits/) | Electrochemistry | `proved` |
| [`LowerEndotacticPersistence/`](Conjectures/LowerEndotacticPersistence/) | Kinetics | `proved` |
| [`PerdewSunFx/`](Conjectures/PerdewSunFx/) | QuantumChemistry | `proved` |
| [`LJ8GlobalMin/`](Conjectures/LJ8GlobalMin/) | Structure | `proved` |
| [`BeIonization/`](Conjectures/BeIonization/) | QuantumChemistry | `proved` |
| [`MullerQ2Atomic/`](Conjectures/MullerQ2Atomic/) | QuantumChemistry | `proved` |
| [`MorseAnd2DLJ/`](Conjectures/MorseAnd2DLJ/) | Structure | `proved` (registered) — see also the `m8_engine/` verification engine below |
| [`CatalysisHopfERK/`](Conjectures/CatalysisHopfERK/) | Kinetics | `proved` |
| [`PhaseEqThermo/`](Conjectures/PhaseEqThermo/) | Thermodynamics | `proved` |
| [`FancherHorowitz/`](Conjectures/FancherHorowitz/) | StatisticalMechanics | `proved` |
| [`Mohar/`](Conjectures/Mohar/) | Structure | `proved` |
| [`ZZUnimodality/`](Conjectures/ZZUnimodality/) | OrganicAndInorganic | `proved` |
| [`ComplexBalancedGAC.lean`](Conjectures/ComplexBalancedGAC.lean) | Kinetics | `proved` (via the `Papers/ComplexBalancedGAC` adapter) |
| [`SquareLatticeSAW.lean`](Conjectures/SquareLatticeSAW.lean) | PolymerAndSoftMatter | `statement_audited` (hash-locked open target) |

### Frontier developments (extended)

Beyond the registered catalog, this archive carries the following frontier developments. These are
honest works in progress: the kernel-verified Lean modules prove exactly the theorems they state,
while the headline open problems remain open in the regimes documented in each directory.

| Development | Status | Summary |
|---|---|---|
| [`CoulombHKVRep/`](Conjectures/CoulombHKVRep/) | `staged` | Quantitative Hohenberg–Kohn stability and Sobolev-domain $v$-representability for 3D Coulomb systems. Kernel-verified Lean 4 certificate suite (114 public declarations across 9 core modules, standard axioms only, `-DwarningAsError=true`), companion manuscript and pure-CPU numerical scripts. The continuum PDE pillars are formalized in a separate companion repository; general $N$-representable regimes remain open as classified in the directory. |
| [`RefinedBMV/`](Conjectures/RefinedBMV/) | `in-progress` | Refined Bessis–Moussa–Villani lower-bound conjecture (Open Quantum Problems 40). Certified Lean 4 modules for structural and partial results (e.g. [`Phase6QmALT/`](Conjectures/RefinedBMV/Phase6QmALT/), [`Phase6R1N1/`](Conjectures/RefinedBMV/Phase6R1N1/)), extensive pure-CPU exact certificates, and a detailed research report. The general lower-bound conjecture remains open. |
| [`CoupledCluster/Stage10Closure/`](Conjectures/CoupledCluster/Stage10Closure/) | `staged` | Stage-10 closure for coupled-cluster CCSD bifurcation and $Z^4_{11}$ support classification. Verified closure modules with design notes under [`stage10_design/`](Conjectures/CoupledCluster/stage10_design/); the design-phase skeletons under `stage10_design/lean_skeletons/` contain `sorry` placeholders by design and are not part of the verified closure. |
| [`MorseAnd2DLJ/m8_engine/`](Conjectures/MorseAnd2DLJ/m8_engine/) | supporting | Verification engine (separation / census / SDP / branch-and-bound, with Lean soundness kernels) backing the Morse and 2D Lennard-Jones global-minimum work. |
| [`UniversalIonization/Stage7/`, `Stage8*/`](Conjectures/UniversalIonization/) | `staged` | Progress toward the still-open atomic ionization bound $N_c(Z) \le Z+1$. [`Stage8Sublinear67/`](Conjectures/UniversalIonization/Stage8Sublinear67/) carries an explicit certified sublinear exclusion $N > Z + 180\,Z^{8/9}$; the general bound for all $Z$ is open. |

---

## `ComparatorChallenges/` — classical comparator statements (8)

Minimal-import classical statements an external reader can re-prove without `chemlib`: **1 proved,
7 statement-audited.** See [`ComparatorChallenges/README.md`](ComparatorChallenges/).

---

## `vendor/`

[`vendor/openai-math-persistence/`](vendor/openai-math-persistence/) is a read-only, Apache-2.0
bounded-persistence proof base used by a subset of the conjecture work. It builds as the
`GACPersistence` library. Prior-art for the complex-balanced global attractor conjecture,
including [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) (MIT), is acknowledged in the
relevant directory READMEs; nothing in this archive reproduces or depends on that work.

---

## Build and verify

Toolchain: **Lean `v4.36.0`**, **Mathlib `v4.36.0`** (`fc4f59e5`), **`chemlib@v0.5.0`**, pinned in
[`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

```bash
# Resolve dependencies (fetches the pinned mathlib + chemlib on first run).
lake exe cache get        # optional: fetch prebuilt mathlib oleans if available
lake build Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
```

The root [`lakefile.toml`](lakefile.toml) declares four libraries — `GACPersistence`, `Papers`,
`Conjectures`, `ComparatorChallenges` — and sets no default target, so a bare `lake build` does
nothing heavy: build an explicit module or library as above. Representative modules across every
subproject compile cleanly on this toolchain (`GACPersistence`, `Papers.DeficiencyTheory.*`,
`Conjectures.CoulombHKVRep.*`, `Conjectures.RefinedBMV.Phase6QmALT.*`,
`Conjectures.UniversalIonization.Stage8Sublinear67.*`, `Conjectures.CoupledCluster.Stage10Closure.*`).

---

## License

Apache-2.0 — see [`LICENSE`](LICENSE). Vendored third-party code under `vendor/` retains its own
upstream license as noted in that directory.

