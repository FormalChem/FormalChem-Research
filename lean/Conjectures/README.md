# Formalized Open Conjectures in Chemistry

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

> **Current Status (`Lean 4.36.0` / `Mathlib v4.36.0`):**
> - **Registered catalog (`registry/formalization.yaml`):** **15 conjecture-track entries** — **14 `proved`** (**966** `standard_only` zero-`sorry` verified declarations) and **1 `statement_audited`** open target (`CONJ-SquareLatticeSAW`, **4** audited declarations).
> - **On-disk Lean footprint:** **18 topic directories + 2 standalone `.lean` files** under `lean/Conjectures/` (**1,788** `.lean` files: **1,511** built by the root `Conjectures` Lake library and **277** Stage 1–9 `CoupledCluster/CC*.lean` modules verified via [`studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh`](../../studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh)), complemented by **12,286** `.lean` files across the standalone workspaces bundled with individual studies under [`studies/`](../../studies/) (cataloged in [`registry/workspaces.json`](../../registry/workspaces.json)).
> - **Manuscripts & guides:** **21** compiled arXiv-ready manuscripts (**437 pages** total), one per study under [`studies/`](../../studies/) (indexed in [`studies/README.md`](../../studies/README.md)) and **16** `DERIVATION.md` guides (**13** in `lean/Conjectures/*/` and **3** in `studies/*/evidence/docs/`). Historical working drafts live in `studies/*/evidence/paper_archive/`.

## Registered conjecture-track entries (15)

| Suite / File | Domain | Thms | Status | Manuscript / Derivation |
|---|---|---:|---|---|
| [`UniversalIonization/`](UniversalIonization/) | `QuantumChemistry` | 62 | `proved` | [arXiv PDF](../../studies/universal-ionization-67/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106392) · [`paper_archive`](../../studies/universal-ionization-67/evidence/paper_archive/main.tex) · [`DERIVATION.md`](UniversalIonization/DERIVATION.md) |
| [`ElectrocatalysisGlobalLimits/`](ElectrocatalysisGlobalLimits/) | `Electrochemistry` | 51 | `proved` | [arXiv PDF](../../studies/electrocatalysis-limits/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106397) · [`paper_archive`](../../studies/electrocatalysis-limits/evidence/paper_archive/main.tex) · [`DERIVATION.md`](ElectrocatalysisGlobalLimits/DERIVATION.md) |
| [`LowerEndotacticPersistence/`](LowerEndotacticPersistence/) | `Kinetics` | 14 | `proved` | [arXiv PDF](../../studies/lower-endotactic-persistence/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106402) · [`paper_archive`](../../studies/lower-endotactic-persistence/evidence/paper_archive/main.tex) · [`DERIVATION.md`](LowerEndotacticPersistence/DERIVATION.md) |
| [`PerdewSunFx/`](PerdewSunFx/) | `QuantumChemistry` | 61 | `proved` | [arXiv PDF](../../studies/perdew-sun-exact-exchange/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106406) · [`studies/perdew-sun-exact-exchange/workspaces/`](../../studies/perdew-sun-exact-exchange/workspaces/) · [`DERIVATION.md`](PerdewSunFx/DERIVATION.md) |
| [`LJ8GlobalMin/`](LJ8GlobalMin/) | `Structure` | 78 | `proved` | [arXiv PDF](../../studies/lj8-global-optimality/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106408) · [`paper_archive`](../../studies/lj8-global-optimality/evidence/paper_archive/main.tex) · [`DERIVATION.md`](LJ8GlobalMin/DERIVATION.md) |
| [`BeIonization/`](BeIonization/) | `QuantumChemistry` | 23 | `proved` | [arXiv PDF](../../studies/be-ionization/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106414) · [`paper_archive`](../../studies/be-ionization/evidence/paper_archive/main.tex) · [`DERIVATION.md`](BeIonization/DERIVATION.md) |
| [`MullerQ2Atomic/`](MullerQ2Atomic/) | `QuantumChemistry` | 149 | `proved` | [arXiv PDF](../../studies/muller-q2-atomic/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106416) · [`paper_archive`](../../studies/muller-q2-atomic/evidence/paper_archive/main.tex) · [`DERIVATION.md`](MullerQ2Atomic/DERIVATION.md) |
| [`MorseAnd2DLJ/`](MorseAnd2DLJ/) | `Structure` | 106 | `proved` | [2D LJ PDF](../../studies/lj2d-clusters-and-morse/paper/main.pdf) · [Morse8 PDF](../../studies/morse8-global-optimality/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106421) · [`DERIVATION.md`](MorseAnd2DLJ/DERIVATION.md) |
| [`CatalysisHopfERK/`](CatalysisHopfERK/) | `Kinetics` | 102 | `proved` | [arXiv PDF](../../studies/catalysis-hopf-erk/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106429) · [`paper_archive`](../../studies/catalysis-hopf-erk/evidence/paper_archive/main.tex) · [`DERIVATION.md`](CatalysisHopfERK/DERIVATION.md) |
| [`PhaseEqThermo/`](PhaseEqThermo/) | `Thermodynamics` | 106 | `proved` | [arXiv PDF](../../studies/phase-eq-nrtl/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106434) · [`paper_archive`](../../studies/phase-eq-nrtl/evidence/paper_archive/main.tex) · [`DERIVATION.md`](PhaseEqThermo/DERIVATION.md) |
| [`FancherHorowitz/`](FancherHorowitz/) | `StatisticalMechanics` | 63 | `proved` | [arXiv PDF](../../studies/fancher-horowitz-tur/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106436) · [`paper_archive`](../../studies/fancher-horowitz-tur/evidence/paper_archive/main.tex) · [`DERIVATION.md`](FancherHorowitz/DERIVATION.md) |
| [`Mohar/`](Mohar/README.md) | `Structure` | 64 | `proved` | [arXiv PDF](../../studies/mohar-median-eigenvalues/paper/main.pdf) · [DOI](https://doi.org/10.5281/zenodo.25106438) · [`paper_archive`](../../studies/mohar-median-eigenvalues/evidence/paper_archive/main.tex) · [`DERIVATION.md`](Mohar/DERIVATION.md) |
| [`ZZUnimodality/`](ZZUnimodality/README.md) | `OrganicAndInorganic` | 86 | `proved` | [arXiv PDF](../../studies/zz-unimodality-log-concavity/paper/main.pdf) · [`DERIVATION.md`](ZZUnimodality/DERIVATION.md) · [`README.md`](ZZUnimodality/README.md) |
| [`ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean) | `Kinetics` | 1 | `proved` | Adapter: [`lean/Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean) |
| [`SquareLatticeSAW.lean`](SquareLatticeSAW.lean) | `PolymerAndSoftMatter` | 4 audited | `statement_audited` | Hash-locked open target (`pending_proof`) |

## Extended frontier & ported flagship suites (5)

Beyond the 15 registered catalog entries above, `lean/Conjectures/` hosts five additional frontier
developments (two of which pair with standalone workspaces under their study's `workspaces/` directory in [`studies/`](../../studies/)):

| Suite | `.lean` files (in `lean/Conjectures/`) | Status | Manuscript / Derivation / Standalone workspace |
|---|---:|---|---|
| [`CoulombHKVRep/`](CoulombHKVRep/README.md) | 10 | `staged` | [arXiv PDF](../../studies/coulomb-hk-vrep/paper/main.pdf) · [`DERIVATION.md`](../../studies/coulomb-hk-vrep/evidence/docs/DERIVATION.md) |
| [`CoupledCluster/`](CoupledCluster/) | 369 | `proved` (Stages 1–12) | [CCD PDF](../../studies/coupled-cluster-ccd/paper/main.pdf) · [CCSD PDF](../../studies/ccsd-complete-intersection/paper/main.pdf) · [`stage10_design/`](../../studies/coupled-cluster-ccd/workspaces/stage10_design/) |
| [`EnzymeCRNT/`](EnzymeCRNT/README.md) | 86 | `proved` | [arXiv PDF](../../studies/enzyme-crnt/paper/main.pdf) · [`DERIVATION.md`](../../studies/enzyme-crnt/evidence/docs/DERIVATION.md) |
| [`LJCrystallization/`](LJCrystallization/README.md) | 40 | `proved` | [Crystallization PDF](../../studies/lj2d-crystallization/paper/main.pdf) · [Surface Energy PDF](../../studies/lj2d-surface-energy/paper/main.pdf) · [`DERIVATION.md`](../../studies/lj2d-crystallization/evidence/docs/DERIVATION.md) |
| [`RefinedBMV/`](RefinedBMV/) | 30 | `in-progress` (all-$n$ $d=3, m=5$ `proved`) | [arXiv PDF](../../studies/refined-bmv-d3-m5/paper/main.pdf) · [`studies/refined-bmv-d3-m5/workspaces/`](../../studies/refined-bmv-d3-m5/workspaces/) |

Foundational notes on the earliest entries:
1. [`lean/Conjectures/ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean) (`M1-GAC-Conjecture`, `Kinetics`, `proved` via [`lean/Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean), `standard_only`, building on vendored Apache-2.0 persistence modules from [`openai/math`](https://github.com/openai/math) Family 149 / [`BitMiracle-AI/detailed-balance-gac`](https://github.com/BitMiracle-AI/detailed-balance-gac) compiled in FormalChem and respectfully acknowledging independent prior-art work reported in [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) [MIT]);
2. [`lean/Conjectures/Mohar/`](Mohar/README.md) (`Conjecture-Mohar-MedianEigenvalues`, `Structure`, `proved`, `standard_only`, 64 verified declarations covering Mohar's median eigenvalue conjecture for all integer $d \ge 2$, disconnected and connected disproofs of Acharya–Jiang–Zhang Conjecture 6.4, quantitative non-projective-plane and $d = 4$ spectral gaps, and structural bounds and moment obstructions toward Conjecture 6.2);
3. [`lean/Conjectures/SquareLatticeSAW.lean`](SquareLatticeSAW.lean) (`CONJ-SquareLatticeSAW`, `PolymerAndSoftMatter`, `statement_audited`, `pending_proof`, hash-locked): the Nienhuis scaling conjecture for self-avoiding walks on the square lattice, stated with real exponents and a strong asymptotic form, with sanity lemmas on the walk counts at $n = 0, 1, 2$ and an independent review confirming the problem is still open.

All remaining multi-domain backlog items below remain `candidate` targets ready for drafting and semantic audit.

---

## Statement standards

### File and naming

- A standalone statement typically lives in `lean/Conjectures/<ProblemSlug>.lean` (Lean module `Conjectures.<ProblemSlug>`), or in `lean/Conjectures/<ProblemSlug>/Statement.lean` when it needs domain-specific helper definitions. A suite may state and prove its results in its own modules, as `lean/Conjectures/Mohar/` does.
- Statements may import Mathlib and stable `Chemlib` definitions, and should keep dependencies light so an outsider can read the claim directly.
- Open conjectures are **never** declared as `axiom`s in `Chemlib/Megatheorems/`.

### Status vocabulary

The canonical catalog statuses are `planned`, `in_progress`, `statement_audited` and `proved`. This document additionally uses **`candidate`**, a backlog-only label for ideas that are not yet drafted in Lean or registered anywhere. A candidate becomes real only when it has a clean Lean 4 statement with explicit `ModelAssumptions` and a literature check confirming the problem is actually open.

### Before a conjecture reaches `statement_audited`

1. **Explicit hypotheses.** Every physical approximation and regularity condition—mass-action kinetics, boundedness, smoothness, non-degeneracy—appears as a typed hypothesis.
2. **Non-vacuity.** Where feasible, include a sanity check that a canonical chemical system satisfies the hypotheses, or that known low-dimensional cases are consistent.
3. **Independent semantic audit.** A reviewer checks that the Lean statement matches the canonical problem in the literature.
4. **Catalog registration.** Add the entry to [`registry/formalization.yaml`](../../registry/formalization.yaml) with `kind: conjecture`, `status: statement_audited`, `audited_declarations` and a `semantic_audit_record`, and index it in [`STATEMENTS.md`](https://github.com/FormalChem/FormalChem/blob/main/docs/STATEMENTS.md).
5. **External claims.** Apply the [upstream policy](https://github.com/FormalChem/FormalChem/blob/main/roadmap/ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy), which is the authoritative statement of the conditions under which an external library, proof or preprint may be treated as verified or used to promote an entry to `proved`.

A complete zero-`sorry` proof or disproof promotes the entry to `proved` and lists it in [`PROOFS.md`](https://github.com/FormalChem/FormalChem/blob/main/docs/PROOFS.md).

---

## Backlog (`candidate`)

### `Kinetics` — chemical reaction network theory

The complex-balanced global attractor conjecture is **not** listed here: FormalChem has kernel-verified statements for the hypothesis sets recorded in `M1-B2`, `M1-GAC-Conjecture` and `M1-GAC-Comparator`. `marpaia/crnt-lean` (MIT) separately reports a Lean 4 formalization of the conjecture, stating a general result alongside documentation that lists proof routes still to be completed; it has not been reproduced or audited here, so its coverage is left as reported. The open targets are the regimes beyond what is verified:

- **Persistence beyond weakly reversible mass-action networks** (`candidate`): general persistence criteria for non-weakly-reversible, non-complex-balanced or non-mass-action networks, including open inflow/outflow systems where the persistence arguments used here do not apply.
- **Global stability of non-mass-action and lateral-interaction kinetics** (`candidate`): global asymptotic stability beyond complex-balanced mass action, covering coverage-dependent, Michaelis–Menten/Hill and power-law networks.
- **Multistationarity and oscillation thresholds** (`candidate`): sharp structural and parametric criteria separating monostationarity, multistationarity and sustained oscillation.

### `Structure` — molecular graphs and mathematical chemistry

- **Gutman molecular graph energy extremals** (`candidate`): extremal results for $E(G) = \sum_i |\lambda_i|$ and related spectral descriptors over molecular trees, benzenoid hydrocarbons and fullerene/cubic graphs.
- **Clar number versus Fries number** (`candidate`): sharp inequalities and extremal characterizations relating maximum disjoint resonant sextets to alternating Kekulé rings in benzenoid systems.
- **Isomer enumeration and chirality invariants** (`candidate`): asymptotic and extremal bounds on stereoisomer counts under valence and ring-strain constraints.

### `QuantumChemistry` — electronic structure and representability

- **Lieb–Oxford optimal exchange–correlation bounds** (`candidate`): tightening the universal constant $C_{\mathrm{LO}}$ for indirect Coulomb interaction energy.
- **Generalized Pauli constraints for pure-state $N$-representability** (`candidate`): characterization and pinning/quasipinning boundaries of the natural-orbital occupation inequalities.
- **$N$-representability bounds for 2-RDMs** (`candidate`): tractable algebraic and semidefinite characterizations beyond $P$, $Q$, $G$ positivity.
- **Density-functional representability and universal functional properties** (`candidate`): $v$-representable densities and derivative discontinuities of the exact Levy–Lieb functional.

### `Thermodynamics` and `StatisticalMechanics`

- **Sharp stability and dissipation bounds** (`candidate`): tight thermodynamic stability inequalities, non-equilibrium entropy-production bounds, and thermodynamic/kinetic uncertainty relations beyond linear response.
- **Phase-transition and uniqueness thresholds in lattice gases** (`candidate`): sharp critical-activity bounds separating uniqueness from coexistence of Gibbs measures on adsorption and crystal lattices.

### `MaterialsAndSolidState`

- **Phase-diagram hull complexity** (`candidate`): combinatorial bounds on convex-hull facets, coexistence simplices and energy-above-hull margins in multi-component systems.

### `SurfaceAndCatalysis` and `Electrochemistry`

- **Beyond-mean-field lateral-interaction bifurcations** (`candidate`): conditions for multistationarity, hysteresis and oscillation with spatially correlated interactions.
- **Multi-intermediate overpotential bounds** (`candidate`): structural lower bounds under constrained adsorption-energy scaling relations.

### `Biochemistry` — metabolic and regulatory networks

- **Multistationarity and oscillation in biochemical networks** (`candidate`): bounds on the number of positive steady states in multi-site phosphorylation cascades, and network-motif conditions for oscillation in Michaelis–Menten and allosteric networks.
