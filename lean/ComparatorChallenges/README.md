# Comparator Challenges

> 中文版： [`README.zh-CN.md`](README.zh-CN.md)。英文页为准；两页在同一次提交内维护。

Minimal-import, self-contained Lean 4 statement targets for headline FormalChem results, in the spirit of the comparator challenges in `openai/math`.

> **Current status:** eight challenges. One is proved — [`ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean), registry entry `M1-GAC-Comparator` with declaration `comparator_globalAttractor`, proved through [`lean/Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean) under `standard_only` axioms. Seven are `statement_audited`: each pairs an unproved general target with a proved witness, is independently reviewed and is pinned in [`registry/statement_hashes.json`](../../registry/statement_hashes.json). No proof of the general statement exists in the repository yet.

| Challenge | Domain | What the statement asks for | Lean declarations |
|---|---|---|---|
| [`CoulsonRushbrooke.lean`](CoulsonRushbrooke.lean) | `Structure` | For a bipartite Hückel matrix with zero diagonal blocks and nonnegative inter-part bond orders, $P(-\lambda) = (-1)^{p+q}P(\lambda)$, and every eigenvalue $\lambda$ is mirrored by $-\lambda$ | `AlternantPairing`, `alternantPairing_witness` |
| [`OnsagerReciprocity.lean`](OnsagerReciprocity.lean) | `Thermodynamics` | At detailed balance the linearised mass-action Jacobian is symmetric after a positive diagonal weighting | `Reciprocity`, `reciprocity_witness` |
| [`BrillouinStationarity.lean`](BrillouinStationarity.lean) | `QuantumChemistry` | For symmetric $F$ and an orthogonal occupied projector $P$, stationarity under every skew-symmetric rotation generator implies $(1-P)FP = 0$ | `FockProjectorStationarity`, `fockProjectorStationarity_witness` |
| [`OneDIsingCorrelation.lean`](OneDIsingCorrelation.lean) | `StatisticalMechanics` | On a finite open Ising chain with at least one bond, uniform nearest-neighbour coupling $J$, zero external field and $\beta > 0$, $\langle\sigma_i\sigma_j\rangle = \tanh(\beta J)^{j-i}$ for $i \le j$ | `CorrelationDecay`, `correlationDecay_witness` |
| [`FloryHugginsSpinodal.lean`](FloryHugginsSpinodal.lean) | `PolymerAndSoftMatter` | Stationarity plus a positive-definite Hessian on the simplex tangent space is sufficient for a strict local minimum | `SpinodalCriterion`, `spinodalCriterion_witness` |
| [`NernstPlanckEquilibrium.lean`](NernstPlanckEquilibrium.lean) | `Electrochemistry` | For one species in a one-dimensional cell, the zero-flux ODE implies the Boltzmann profile $c(x) = c(0)\,e^{-\kappa z(\phi(x)-\phi(0))}$ | `ZeroFluxEquilibrium`, `zeroFluxEquilibrium_witness` |
| [`GaleNikaidoInjectivity.lean`](GaleNikaidoInjectivity.lean) | `Kinetics` | With strictly positive rate constants and a P-matrix Jacobian throughout the positive orthant, the mass-action velocity field is injective on that orthant | `InjectivityCriterion`, `injectivityCriterion_witness` |

## Why this directory exists

A large formalization library accumulates helper modules, tactics and domain abstractions. Those are useful for proving and harmful for auditing: a reader who wants to know exactly what is claimed should not have to reconstruct it from the library's internals.

A comparator challenge is therefore a single compact file that states the claim with as little machinery as possible. A reviewer reads it directly, and an independent prover—human or automated—can submit an alternative proof against the same Lean type signature.

## Specification

Each challenge lives in `lean/ComparatorChallenges/<ChallengeSlug>/` or as a standalone `lean/ComparatorChallenges/<ChallengeSlug>.lean` (Lean module `ComparatorChallenges.<ChallengeSlug>`).

1. **Minimal imports.** Lean core and Mathlib only, plus—when genuinely essential—audited `Chemlib` definitions with zero axioms. No proof-engineering helpers, no custom tactics, no non-standard axioms.
2. **Explicit physical assumptions.** Every empirical or regime assumption (mass action, Butler–Volmer kinetics, site conservation, mean-field interaction, ideal-solution chemical potential) appears as a typed parameter or assumption structure in the challenge signature. A solution must satisfy the exact universally quantified statement without strengthening hypotheses or specializing parameters.
3. **Zero-`sorry` solutions.** Every claimed solution compiles against the challenge statement with zero `sorry`. A challenge file may include a proved witness; a proof of the general target belongs in a separate file. The independent semantic-audit records are archived read-only in [`../../docs/AUDIT_ARCHIVE.md`](../../docs/AUDIT_ARCHIVE.md).

`autoImplicit = false` and `relaxedAutoImplicit = false` are set project-wide in `lakefile.toml`, so an unbound identifier in a challenge is an error rather than a silently generalized variable.

## Verification

This repository ships three self-contained verification entry points; no external CI harness is required.

1. **Kernel build.** Each challenge compiles against the pinned toolchain:

   ```bash
   lake build ComparatorChallenges.<ModuleName>
   ```

   The Lean kernel checks that every proof inhabits its stated type. The challenge files use minimal imports (Lean core and Mathlib only, plus audited `chemlib` definitions where genuinely essential) and no project-local tactics.

2. **Statement lock.** The exact statement sources reviewed by the semantic audit are hash-locked in [`../../registry/statement_hashes.json`](../../registry/statement_hashes.json). Verify that the checked-in statements are byte-identical to the audited versions:

   ```bash
   python3 -B scripts/check_statement_hashes.py
   ```

   The checker prints one line per locked file and exits `0` only when every digest matches.

3. **Audit history.** The independent dual-blind semantic-audit records are archived read-only in [`../../docs/AUDIT_ARCHIVE.md`](../../docs/AUDIT_ARCHIVE.md), including both reviewers' verdicts and the conservative joint verdict.

The seven `statement_audited` challenges pair an unproved general target with a proved witness; neither the statement lock nor the audit archive certifies a proof of the general statement, because none exists in this repository.

## Relation to the full library

The challenge is written from the paper formalization, never the other way round: `M1-GAC-Comparator` is discharged by `ComparatorAdapter.lean` in the paper suite, and the adapter is what the kernel audits. What the catalog describes is metadata and the registered theorem set—entry ID, domain, path, status, axiom profile and declarations—not a definitional comparison of the two Lean signatures. A reader who wants the strongest guarantee should compare the two statements by inspecting them; definitional signature comparison against external `comparator`-style checkers is not provided in this archive.
