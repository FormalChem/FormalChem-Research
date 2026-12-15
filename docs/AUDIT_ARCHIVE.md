# Semantic Audit Archive (read-only)

This document is a **read-only historical archive** of the independent semantic-audit records
for the research entries catalogued in [`../formalization.yaml`](../formalization.yaml).

The Lean kernel verifies that a proof inhabits a stated type; it cannot verify that the type
faithfully represents the intended chemistry or physics. The project therefore maintains an
append-only registry of dual-blind semantic audits: each audited entry was reviewed
independently, without cross-reading, by two reviewers from distinct model families, and each
record prints both individual verdicts and the conservative joint verdict (the stricter of the
two). This archive preserves the audit history as of the project revision from which this
repository was assembled.

- **Coverage.** 53 records covering 23 of the 31 catalogued entries. The seven comparator
  challenges (`CMP-*`) and `CONJ-SquareLatticeSAW` are `statement_audited`, not `proved`, and
  carry no semantic-audit record; the remaining 23 entries have one or more versioned records.
- **Append-only versioning.** Records are named `SA-<entry_id>-v<n>`; a later version supersedes
  an earlier one but earlier records are preserved verbatim rather than edited or deleted.
- **Normalization.** Reviewer identifiers have been normalized to public model *families*
  (Claude / GPT / Gemini) for this public archive. The full-fidelity record set, including
  per-reviewer version identifiers, is retained in the project's internal registry.
- **Scope note.** Some records reference the upstream project's continuous-integration tooling
  and repository scripts. That tooling is not bundled in this archive; only the verification
  entry points described in the top-level [`../README.md`](../README.md) are provided here.
- **Integrity.** For entries with a statement lock, see
  [`../scripts/statement_hashes.json`](../scripts/statement_hashes.json) and
  [`../scripts/check_statement_hashes.py`](../scripts/check_statement_hashes.py).

## Record index

| record_id | entry_id | verdict | derived_status |
|---|---|---|---|
| `SA-Conjecture-UniversalIonization-v1` | `Conjecture-UniversalIonization` | `verified_with_caveats` | `current` |
| `SA-Conjecture-ElectrocatalysisGlobalLimits-v1` | `Conjecture-ElectrocatalysisGlobalLimits` | `verified_with_caveats` | `current` |
| `SA-Conjecture-LowerEndotacticPersistence-v1` | `Conjecture-LowerEndotacticPersistence` | `verified_faithful` | `current` |
| `SA-Conjecture-PerdewSun-ExactExchangeBound-v1` | `Conjecture-PerdewSun-ExactExchangeBound` | `verified_with_caveats` | `current` |
| `SA-Conjecture-LJ8-GlobalOptimality-v1` | `Conjecture-LJ8-GlobalOptimality` | `verified_with_caveats` | `current` |
| `SA-Conjecture-Be-IonizationBound-v1` | `Conjecture-Be-IonizationBound` | `verified_with_caveats` | `current` |
| `SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1` | `Conjecture-Muller-AtomicQ2-PowerThreshold` | `needs_revision` | `current` |
| `SA-Conjecture-2DLJ5to7-GlobalOptimality-v1` | `Conjecture-2DLJ5to7-GlobalOptimality` | `needs_revision` | `current` |
| `SA-Conjecture-CatalysisHopf-ERK-v1` | `Conjecture-CatalysisHopf-ERK` | `needs_revision` | `current` |
| `SA-Conjecture-PhaseEq-NRTL-Wilson-v1` | `Conjecture-PhaseEq-NRTL-Wilson` | `verified_with_caveats` | `current` |
| `SA-Conjecture-FancherHorowitz-TUR-v1` | `Conjecture-FancherHorowitz-TUR` | `needs_revision` | `current` |
| `SA-Conjecture-Mohar-MedianEigenvalues-v1` | `Conjecture-Mohar-MedianEigenvalues` | `needs_revision` | `current` |
| `SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2` | `Conjecture-Muller-AtomicQ2-PowerThreshold` | `verified_with_caveats` | `current` |
| `SA-Conjecture-2DLJ5to7-GlobalOptimality-v2` | `Conjecture-2DLJ5to7-GlobalOptimality` | `verified_with_caveats` | `current` |
| `SA-Conjecture-CatalysisHopf-ERK-v2` | `Conjecture-CatalysisHopf-ERK` | `verified_with_caveats` | `current` |
| `SA-Conjecture-FancherHorowitz-TUR-v2` | `Conjecture-FancherHorowitz-TUR` | `verified_with_caveats` | `current` |
| `SA-Conjecture-Mohar-MedianEigenvalues-v2` | `Conjecture-Mohar-MedianEigenvalues` | `verified_with_caveats` | `current` |
| `SA-Conjecture-UniversalIonization-v2` | `Conjecture-UniversalIonization` | `verified_with_caveats` | `current` |
| `SA-Conjecture-ElectrocatalysisGlobalLimits-v2` | `Conjecture-ElectrocatalysisGlobalLimits` | `verified_with_caveats` | `current` |
| `SA-Conjecture-LowerEndotacticPersistence-v2` | `Conjecture-LowerEndotacticPersistence` | `verified_faithful` | `current` |
| `SA-Conjecture-PerdewSun-ExactExchangeBound-v2` | `Conjecture-PerdewSun-ExactExchangeBound` | `verified_with_caveats` | `current` |
| `SA-M1-B1-v1` | `M1-B1` | `verified_faithful` | `current` |
| `SA-M1-B2-v1` | `M1-B2` | `verified_with_caveats` | `current` |
| `SA-M1-A1-v1` | `M1-A1` | `needs_revision` | `current` |
| `SA-M1-A2-v1` | `M1-A2` | `verified_faithful` | `current` |
| `SA-M4-A4-v1` | `M4-A4` | `verified_with_caveats` | `current` |
| `SA-M4-A5-v1` | `M4-A5` | `verified_faithful` | `current` |
| `SA-M4-A6-v1` | `M4-A6` | `verified_with_caveats` | `current` |
| `SA-Conjecture-Clar-ZZ-Unimodality-v1` | `Conjecture-Clar-ZZ-Unimodality` | `needs_revision` | `current` |
| `SA-M1-GAC-Conjecture-v1` | `M1-GAC-Conjecture` | `verified_with_caveats` | `current` |
| `SA-M1-A1-v2` | `M1-A1` | `needs_revision` | `current` |
| `SA-Conjecture-ElectrocatalysisGlobalLimits-v3` | `Conjecture-ElectrocatalysisGlobalLimits` | `verified_with_caveats` | `current` |
| `SA-Conjecture-CatalysisHopf-ERK-v3` | `Conjecture-CatalysisHopf-ERK` | `verified_with_caveats` | `current` |
| `SA-M1-B1-v2` | `M1-B1` | `verified_faithful` | `current` |
| `SA-M1-B2-v2` | `M1-B2` | `verified_with_caveats` | `current` |
| `SA-M1-A2-v2` | `M1-A2` | `verified_faithful` | `current` |
| `SA-M4-A5-v2` | `M4-A5` | `verified_faithful` | `current` |
| `SA-M4-A6-v2` | `M4-A6` | `verified_with_caveats` | `current` |
| `SA-M1-GAC-Conjecture-v2` | `M1-GAC-Conjecture` | `verified_with_caveats` | `current` |
| `SA-Conjecture-CatalysisHopf-ERK-v4` | `Conjecture-CatalysisHopf-ERK` | `verified_with_caveats` | `current` |
| `SA-Conjecture-ElectrocatalysisGlobalLimits-v4` | `Conjecture-ElectrocatalysisGlobalLimits` | `verified_with_caveats` | `current` |
| `SA-Conjecture-Mohar-MedianEigenvalues-v3` | `Conjecture-Mohar-MedianEigenvalues` | `verified_with_caveats` | `current` |
| `SA-M1-A1-v3` | `M1-A1` | `needs_revision` | `current` |
| `SA-M1-A2-v3` | `M1-A2` | `verified_faithful` | `current` |
| `SA-M1-B1-v3` | `M1-B1` | `verified_faithful` | `current` |
| `SA-M1-B2-v3` | `M1-B2` | `verified_with_caveats` | `current` |
| `SA-M4-A4-v2` | `M4-A4` | `verified_with_caveats` | `current` |
| `SA-M4-A5-v3` | `M4-A5` | `verified_faithful` | `current` |
| `SA-M4-A7-v1` | `M4-A7` | `needs_revision` | `current` |
| `SA-M4-A7-v2` | `M4-A7` | `verified_with_caveats` | `current` |
| `SA-M1-A1-v4` | `M1-A1` | `verified_faithful` | `current` |
| `SA-Conjecture-Clar-ZZ-Unimodality-v2` | `Conjecture-Clar-ZZ-Unimodality` | `verified_faithful` | `current` |
| `SA-M1-GAC-Comparator-v1` | `M1-GAC-Comparator` | `verified_faithful` | `current` |

---

## Audit records

### SA-Conjecture-UniversalIonization-v1


```yaml
record_id: SA-Conjecture-UniversalIonization-v1
audit_kind: catalog_entry
entry_id: Conjecture-UniversalIonization
module: Conjectures/UniversalIonization
watched_files:
  - Conjectures/UniversalIonization/IntervalArith.lean
  - Conjectures/UniversalIonization/SecantConcavity.lean
  - Conjectures/UniversalIonization/CosineSOSCore.lean
  - Conjectures/UniversalIonization/CertC1.lean
  - Conjectures/UniversalIonization/CertC2.lean
  - Conjectures/UniversalIonization/CertC3.lean
  - Conjectures/UniversalIonization/HPSAlgebraS3.lean
  - Conjectures/UniversalIonization/HPSAlgebraOther.lean
  - Conjectures/UniversalIonization/MainTheorems.lean
  - PAPERS.md
  - Conjectures/UniversalIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 62
audited_declarations:
  - Conjectures.UniversalIonization.IntervalArith.fdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.cdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.expFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.cosFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty
  - Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
  - Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound
  - Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound
  - Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
  - Conjectures.UniversalIonization.CertC1.check_C1_s3_m1
  - Conjectures.UniversalIonization.CertC1.cert_c1_nonneg
  - Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
  - Conjectures.UniversalIonization.CertC2.check_C2_s3_m6
  - Conjectures.UniversalIonization.CertC2.cert_c2_nonneg
  - Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
  - Conjectures.UniversalIonization.CertC3.check_C3_s2_m4
  - Conjectures.UniversalIonization.CertC3.cert_c3_nonneg
  - Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
  - Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt
  - Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
  - Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt
  - Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4
  - Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

- **`checks.symbol`**: All 62 registered declarations across 9 modules match the companion manuscript layer by layer: fixed-point interval arithmetic (`fdiv_sound`, `cdiv_sound`, `expFixed_sound`, `cosFixed_sound`, `20 < e³ < 21`), secant-concavity leaf checker (`secant_concavity_lower_bound`, `checkLeaves_sound`, `certH_nonneg_of_checkLeaves`), cosine sum-of-squares core and radial infimum `β_s^rad` (`pointwise_cosine_sos_s3/s2`, discrete full/off-diagonal sums, `betaRad_le_one`, `betaRad_ge_of_cert_s3/s2`), three kernel-checked rational certificates `C1` (`β_3^rad ≥ 91/100`), `C2` (`β_3^rad ≥ 2297/2500`), `C3` (`β_2^rad ≥ 4327/5000`), and all HPS/BGB/Hartree ionization bounds (fermions `s = 3` for `Z ≥ 4, 2, 1` with `c = 3.91, 3.96, 4.11`; `s = 2` for `Z ≥ 2` with `c = 2.87`; Hartree `N_h ≤ (6250/4327) Z`; bosons for `Z ≥ 10, 12`; plus the 7 `*_allN` universal-`N` forms).
- **`checks.premises`**: `checkLeaves_sound` covers `[0, 3]` and requires the explicit tail budget to extend to `u ≥ 0`. Atomic bounds consume named input records (`HPSAtomInputS3`, `HPSAtomInputS2`, `BGBBosonInputS2`, `HartreeInputS2`): the HPS and BGB interfaces carry `2 ≤ N`, `0 ≤ α`, `β_rad ≤ β`, mean-field and kinetic/BGB inequalities, Lieb's `N < 2Z + 1`, and for `BGBBosonInputS2` the sign conditions `0 < C_IE` and `0 ≤ D` (the numerical upper bounds `C_IE ≤ 1242/10000` and `D ≤ 4433118/10000000` are passed separately as `hCIE` and `hD` to the boson ionization theorems); `HartreeInputS2` carries `0 < Z`, `β_rad ≤ β`, and the Benguria–Tubino (2022, Theorem 3.1) inequality `hbt : N_h ≤ (5 / (4 * β)) * Z` (positivity of `β` is derived from the `C3` bound `4327/5000 ≤ β_rad` together with `β_rad ≤ β`), yielding `N_h ≤ (6250/4327) Z`. The three HPS and BGB interfaces (`HPSAtomInputS3`, `HPSAtomInputS2`, `BGBBosonInputS2`) carry kernel-checked nonemptiness witnesses (`nonempty_witness`, `fermion_s3_interface_nonempty`, `fermion_s2_interface_nonempty`, `boson_s2_interface_nonempty`, e.g. `(Z, N) = (10, 10)` for `s = 3` and `(12, 2)` for `s = 2`); no separate registered nonemptiness witness is listed for `HartreeInputS2`. Dropping `β_rad ≤ β` severs transfer of the certified radial constant to the mean-field or Hartree bound; dropping `hlieb`, `hkinetic`, or `hbt` removes the `Z`-cutoffs and `N`-vs-`Z` linkage; fixing `Z` and taking arbitrarily large `N` refutes any bound without the input record.
- **`checks.strength`**: Unconditional kernel-checked radial constant lower bounds (`decide +kernel`) paired with conditional non-asymptotic ionization bounds matching all rational constants and `Z`-cutoffs in the companion paper. `*_allN` closes `N ≤ 1` automatically while still requiring the input hypothesis for `N ≥ 2`.
- **`boundaries`**: **Disclosed conditional reduction**: the ionization theorems quantify over abstract real tuples satisfying the HPS/BGB/Hartree inequalities and do not formalize the `N`-electron Schrödinger operator or `N_c(Z)` directly (interface witnesses certify algebraic satisfiability only). No proof of irrationality of `β_rad` is registered (any remark on irrationality in the companion manuscript lies outside registered Lean scope); strict numerical improvement over literature `m_3 = 0.8941` / `m_2 = 0.8284` is not separately registered.
- **`evidence`**: Primary references: Companion paper `Conjectures/UniversalIonization/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106392`, `tab:modules`, `def:radialdomain`, `rem:assumptions`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.IntervalArith \
  Conjectures.UniversalIonization.IntervalArith.fdiv_sound Conjectures.UniversalIonization.IntervalArith.cdiv_sound Conjectures.UniversalIonization.IntervalArith.expFixed_sound \
  Conjectures.UniversalIonization.IntervalArith.cosFixed_sound Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.SecantConcavity Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CosineSOSCore \
  Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3 Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3 \
  Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2 \
  Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3 Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC1 Conjectures.UniversalIonization.CertC1.check_C1_s3_m1 Conjectures.UniversalIonization.CertC1.cert_c1_nonneg Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC2 Conjectures.UniversalIonization.CertC2.check_C2_s3_m6 Conjectures.UniversalIonization.CertC2.cert_c2_nonneg Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC3 Conjectures.UniversalIonization.CertC3.check_C3_s2_m4 Conjectures.UniversalIonization.CertC3.cert_c3_nonneg Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraS3 \
  Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2 \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraOther \
  Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness \
  Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10 Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.MainTheorems \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2 \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2 Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10 \
  Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12 Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4 Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty \
  Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

### SA-Conjecture-ElectrocatalysisGlobalLimits-v1


```yaml
record_id: SA-Conjecture-ElectrocatalysisGlobalLimits-v1
audit_kind: catalog_entry
entry_id: Conjecture-ElectrocatalysisGlobalLimits
module: Conjectures/ElectrocatalysisGlobalLimits
watched_files:
  - Conjectures/ElectrocatalysisGlobalLimits/Statement.lean
  - Conjectures/ElectrocatalysisGlobalLimits/Core.lean
  - Conjectures/ElectrocatalysisGlobalLimits/CompatOER.lean
  - Conjectures/ElectrocatalysisGlobalLimits/SabatierLSR.lean
  - Conjectures/ElectrocatalysisGlobalLimits/TafelNoGo.lean
  - Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean
  - Papers/ElectrocatalysisHER_OER/Defs.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - PAPERS.md
  - Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_framework.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite3.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 51
audited_declarations:
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

- **`checks.symbol`**: All 51 wrapper declarations in `Statement.lean` correspond one-to-one with `appendix.tex` #1–#51 and their source proofs across `Core`, `CompatOER`, `SabatierLSR`, `TafelNoGo`, and `NonlinearCO2RR`: `C0`–`C3` (weighted exponential Jensen + equality iff, unique positive normalized unicyclic steady state, Christiansen exponential flux ratio, 4-step OER compatibility); `1A`–`1B` (m-step Sabatier global ceiling, `m = 1` identity, `m ≥ 2` equality iff, `(m, m²)` single-term bracket, heterogeneous harmonic bounds, 4-step OER LSR ceilings, crossover, `α = 1/2` ratio limit `2 exp(-βδ/4)`, 3-term doubling); `2A`–`2C` (exact `-log Z` and `log J` derivatives, `α̃` envelope, `dα̃/dη = -f Var`, strict concavity of `log J` for `m ≥ 2`, monotone Tafel slope, Popoviciu `-(b-a)²/4` bound, parallel two-cycle positive-curvature witness `1/16 - 64/63²`); `3A`–`3C` (unique positive simplex steady state for 5-variable CO₂RR/HER, quadratic selectivity ceiling + `ε`-tightness, elasticity identity, sensitivity envelope).
- **`checks.premises`**: `UnicyclicECatParams m` (`NeZero m`, positive `ν_i, β, f, ∑ n_i`, gauge-fixed `∑ dG0 = 0`), unit electron count `n_i = 1` and uniform `α` for homogeneous `1A`, `m ≥ 2` and `0 < α_i < 1` for heterogeneous/LSR bounds, `η > 0`, and 10 strictly positive rate constants in `CO2RRHERRates`. Explicit witnesses inhabit the structures (`thm2c_parallel_two_cycle_positive_curvature_witness` and `thm3b_co2rr_selectivity_eps_tight`). Counterexamples: dropping rate positivity degenerates the Christiansen denominator; dropping `n_i = 1` invalidates the Sabatier factor `m`; dropping `0 < α < 1` breaks `α^α (1-α)^{1-α}`; dropping the quadratic step `k₂` collapses the CO₂RR selectivity bound to the linear case.
- **`checks.strength`**: Exact in dimensionless overpotential `u = fη > 0`; all constants (`(m, m²)`, `1/4`, `1/16 - 64/63²`, quadratic root) match the companion paper verbatim. In `2B`, strict concavity of `log J` holds for `m ≥ 2` at `η > 0`; `2C` proves that summing two individually concave unicyclic fluxes can yield positive curvature.
- **`boundaries`**: Applies strictly to the frozen Butler–Volmer mass-action unicyclic and 7-step CO₂RR/HER models (not physical electrodes with transport or double-layer effects); `thm1b_oer_lsr_half_ceiling_ratio_tendsto` applies to the ceiling ratio, not a claim that measured flux ratios attain that limit; strict Tafel-slope monotonicity additionally requires nonnegative `n_i, α_i`; `thm3a` proves steady-state uniqueness on the simplex without proving dynamical convergence; `thm3b` proves `ε`-tightness rather than attainment; `thm2b_log_flux_second_deriv_eq` expresses the second derivative via nested `deriv` at `η > 0`.
- **`evidence`**: Primary references: Companion paper `Conjectures/ElectrocatalysisGlobalLimits/paper/` (`main.tex`, `appendix.tex`, `sec_framework.tex`, `sec_suite1–3.tex`; Zenodo DOI `10.5281/zenodo.25106397`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.ElectrocatalysisGlobalLimits.Statement \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1 Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

### SA-Conjecture-LowerEndotacticPersistence-v1


```yaml
record_id: SA-Conjecture-LowerEndotacticPersistence-v1
audit_kind: catalog_entry
entry_id: Conjecture-LowerEndotacticPersistence
module: Conjectures/LowerEndotacticPersistence
watched_files:
  - Conjectures/LowerEndotacticPersistence/Defs.lean
  - Conjectures/LowerEndotacticPersistence/LowerEndotactic.lean
  - Conjectures/LowerEndotacticPersistence/CaratheodoryMono.lean
  - Conjectures/LowerEndotacticPersistence/Main.lean
  - Conjectures/LowerEndotacticPersistence/OneSidedBarrier.lean
  - Conjectures/LowerEndotacticPersistence/GMASRegime2A.lean
  - Conjectures/LowerEndotacticPersistence/Examples/BlowUp3D.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean
  - PAPERS.md
  - Conjectures/LowerEndotacticPersistence/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 14
audited_declarations:
  - LowerEndotacticPersistence.isLowerEndotactic_iff_witness
  - LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
  - LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
  - LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
  - LowerEndotacticPersistence.blowup3D_isLowerEndotactic
  - LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic
  - LowerEndotacticPersistence.blowup3D_not_weaklyReversible
  - LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed
  - LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
  - LowerEndotacticPersistence.gmas_regime2A_linkage_persistence
  - LowerEndotacticPersistence.gmas_regime2A_global_persistence
  - LowerEndotacticPersistence.gmas_regime2A_3D_example
```

- **`checks.symbol`**: All 14 registered declarations match the companion manuscript verbatim: lower-endotactic witness characterizations (`isLowerEndotactic_iff_witness`, `exists_single_strict_witness_of_lowerEndotactic`), affine-minimum monotonicity along Carathéodory trajectories (`caratheodory_affineMinimum_monotoneOn`), arbitrary-positive-dimension uniform persistence (`uniform_persistence_of_lowerEndotactic_caratheodory`, with `ε` quantified before `κ, x₀, x`), positive `liminf` and integer-complex corollaries (`liminf_pos_of_lowerEndotactic_caratheodory`, `bounded_persistent_of_lowerEndotactic`), all 5 `BlowUp3D` dichotomy theorems (lower-endotactic, not ordinary endotactic, not weakly reversible, no global positive solution from `(1, 1, 4)`, bounded persistent solution from `(1, 1, 1)`), and all 3 `GMASRegime2A` theorems (linkage persistence, global affine-diagonal persistence, 3D inhibitory example).
- **`checks.premises`**: Consumes `0 < d`, `IsLowerEndotactic N` (quantifying over nonnegative `r ∈ ℝ^d_{≥ 0}`), `0 < kmin ≤ kmax`, `0 < δ₀ ≤ M`, measurable a.e. `[kmin, kmax]` rate history `κ`, positive Carathéodory solution, and the a priori upper bound `x_i(t) ≤ M` for all `t ≥ 0`. Explicit finite networks (`blowup3DNetwork` and the 3D inhibitory GMAS network) witness non-vacuity of both sides of the boundedness dichotomy. Counterexample for dropping the a priori upper bound: the companion paper's unbounded 2D network (`0 → X, 0 → Y, X+Y → Y`, not itself registered) has `x(t) → 0`; dropping `0 < d` makes `Fin d` empty; dropping `0 < kmin` or positivity breaks the Carathéodory integral estimates.
- **`checks.strength`**: Quantifier order matches the paper clause by clause (`ε` depends only on `(N, kmin, kmax, M, δ₀)`), proved constructively via one-sided barriers rather than non-constructive compactness; positive `liminf` holds even when `M` varies per trajectory.
- **`boundaries`**: Positivity, global forward existence, and the upper bound `M` are inputs rather than derived consequences; `blowup3D_no_global_positive_solution_from_blowup_seed` proves non-existence of a global positive solution without registering an explicit finite blow-up time; GMAS Regime 2A covers a strict subclass (classwise lower-endotactic networks with positive diagonal scaling `D` and per-class affine kinetic orders); `r = 0` is vacuously satisfied as intended; real-complex networks generalize integer complexes (embedded via `ofNatNetwork`).
- **`evidence`**: Primary references: Companion paper `Conjectures/LowerEndotacticPersistence/paper/main.tex` (`tab:correspondence`, `thm:main`, `rem:quantifiers`, `thm:3dblowup`, `thm:gmas`; Zenodo DOI `10.5281/zenodo.25106402`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.LowerEndotactic LowerEndotacticPersistence.isLowerEndotactic_iff_witness LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.CaratheodoryMono LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Main LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D \
  LowerEndotacticPersistence.blowup3D_isLowerEndotactic LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic LowerEndotacticPersistence.blowup3D_not_weaklyReversible \
  LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.GMASRegime2A LowerEndotacticPersistence.gmas_regime2A_linkage_persistence LowerEndotacticPersistence.gmas_regime2A_global_persistence LowerEndotacticPersistence.gmas_regime2A_3D_example
```

### SA-Conjecture-PerdewSun-ExactExchangeBound-v1


```yaml
record_id: SA-Conjecture-PerdewSun-ExactExchangeBound-v1
audit_kind: catalog_entry
entry_id: Conjecture-PerdewSun-ExactExchangeBound
module: Conjectures/PerdewSunFx
watched_files:
  - Conjectures/PerdewSunFx/Sub120/Sub120MainBound.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Envelope.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Exchange.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Model.lean
  - Conjectures/PerdewSunFx/Core/SlaterExchange.lean
  - Conjectures/PerdewSunFx/Core/ScaleLocalizedBochner.lean
  - Conjectures/PerdewSunFx/N2/RadialN2Bound.lean
  - Conjectures/PerdewSunFx/N2/MonopoleTransfer.lean
  - Conjectures/PerdewSunFx/N2/Newton.lean
  - Conjectures/PerdewSunFx/N2/AngularConstants.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereMeasure.lean
  - Conjectures/PerdewSunFx/N2Bridge/PolarTransport.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialVolume.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/AngularMoments.lean
  - Conjectures/PerdewSunFx/N2Bridge/PairCoordinates.lean
  - Conjectures/PerdewSunFx/N2Bridge/NewtonShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialCoulomb.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellForm.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellL2.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleOperator.lean
  - Conjectures/PerdewSunFx/N2Bridge/AffineResidual.lean
  - Conjectures/PerdewSunFx/N2Bridge/VectorShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/LogRadius.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellData.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellEnergy.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialSlaterN2.lean
  - PAPERS.md
  - Conjectures/PerdewSunFx/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 61
audited_declarations:
  - PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159
  - PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992
  - PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120
  - PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound
  - PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
  - PerdewSunFx.N2.sphereArea_real_univ
  - PerdewSunFx.N2.polar_preserves
  - PerdewSunFx.N2.integral_spherical_coordinates
  - PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
  - PerdewSunFx.N2.measurePreserving_sphereRadius
  - PerdewSunFx.N2.measurePreserving_radius
  - PerdewSunFx.N2.radialVolume_ae_pos
  - PerdewSunFx.N2.integral_radialVolume
  - PerdewSunFx.N2.integral_norm_eq_radialVolume
  - PerdewSunFx.N2.integrable_norm_iff_radialVolume
  - PerdewSunFx.N2.integral_sphereProbability
  - PerdewSunFx.N2.integral_radialVolume_sphereProbability
  - PerdewSunFx.N2.sphereArea_integral_inner
  - PerdewSunFx.N2.sphereArea_map_inner
  - PerdewSunFx.N2.sphereProbability_integral_zonal
  - PerdewSunFx.N2.sphereLinear_mean
  - PerdewSunFx.N2.sphereLinear_second_moment
  - PerdewSunFx.N2.shellLinear_memLp_top
  - PerdewSunFx.N2.dipoleProjection_orthogonal
  - PerdewSunFx.N2.sphere_zonal_linear_moment
  - PerdewSunFx.N2.measurePreserving_shellPairPoint
  - PerdewSunFx.N2.integral_shellPairPoint
  - PerdewSunFx.N2.sphere_shell_distance
  - PerdewSunFx.N2.sphereArea_newton_shell
  - PerdewSunFx.N2.sphereArea_dipole_shell
  - PerdewSunFx.N2.sphereProbability_newton_shell
  - PerdewSunFx.N2.lintegral_radial_coulomb
  - PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf
  - PerdewSunFx.N2.finiteCoulomb_radial_iff
  - PerdewSunFx.N2.shellForm_integrable
  - PerdewSunFx.N2.shellForm_symmetric
  - PerdewSunFx.N2.shellForm_schur_add
  - PerdewSunFx.N2.unitShellKernel_L2_bound
  - PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
  - PerdewSunFx.N2.unitShellKernel_continuous
  - PerdewSunFx.N2.shellForm_mean_zero_dipole_add
  - PerdewSunFx.N2.shellForm_mean_zero_dipole
  - PerdewSunFx.N2.shellForm_covariance_dipole
  - PerdewSunFx.N2.shell_affine_residual_bound
  - PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
  - PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable
  - PerdewSunFx.N2.radialDipoleTerm_ae_nonneg
  - PerdewSunFx.N2.radial_dipole_mass_two
  - PerdewSunFx.N2.norm_blochPoint_le_one
  - PerdewSunFx.N2.blochPoint_aestronglyMeasurable
  - PerdewSunFx.N2.norm_shellMeanBloch_le_one
  - PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable
  - PerdewSunFx.N2.radialNonradialDeficit_nonneg
  - PerdewSunFx.N2.radial_spin_balance
  - PerdewSunFx.N2.spin_radial_bound
  - PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton
  - PerdewSunFx.N2.n2_radial_exchange_monopole_split
  - PerdewSunFx.N2.radialSlaterN2_deficit
  - PerdewSunFx.N2.radialSlaterN2_bound
```

- **`checks.symbol`**: All 61 registered declarations across 19 modules match the companion manuscript: 7 `Sub120` theorems establish the polarized Slater exchange bound `C_pol ≤ 2789639/2500000 = 1.1158556`, closed-shell unpolarized bound `1107069/1250000 = 0.8856552`, enhancement factor `F_x ≤ 2997917/2500000 = 1.1991668 < 6/5 = 1.20`, and strict margins below the prior signed bound (`5698489/5000000`) and classical negative-correlation barrier `(3/2)(π/6)^{1/3}`; 54 `N2Bridge` theorems connect spherical measure (`4π`), polar transport, radial volume, zonal/dipole projections, Newton shell identity (`4π / max r s`), shell `L²`/dipole bounds, Bloch-vector shell bounds, the exact `N = 2` radial monopole-plus-spin split (`n2_radial_exchange_monopole_split`), `OneElectronRadialCoulombBound C ↔ OneElectronNewtonBound C`, and the conditional radial transfer with `1/1000` nonradial deficit (`radialSlaterN2_deficit`, `radialSlaterN2_bound`).
- **`checks.premises`**: `SlaterOrbitals N` supplies finite orthonormal measurable square-integrable complex orbitals in `ℝ³`; `Sub120` envelope checks run via `decide +kernel` on explicit rational tables; `N2` theorems additionally consume radial total density `density φ x = ρRad ‖x‖`, `FiniteCoulomb (density φ)`, `Integrable (ρ^{4/3})`, `27/25 ≤ C`, and `OneElectronRadialCoulombBound C`; intermediate dipole covariance lemmas require zero spherical mean and strict radius ratio `t < 1`. Non-vacuous across all `N` (including `N = 0, 1` and the uniform-ball hedgehog example). Dropping `FiniteCoulomb` allows infinite exchange energy; dropping radial symmetry breaks the monopole split; dropping `C ≥ 27/25` leaves the proved shell-dipole regime.
- **`checks.strength`**: Exact match to the kernel-checked `1.1158556` / `0.8856552` / `1.1991668 < 1.20` constants. Energy inequalities are stated in `ℝ≥0∞` with `≤` (strictness sits in `2997917/2500000 < 6/5`, giving strict `F_x < 1.20` whenever `0 < ∫ ρ^{4/3} < ∞`; at `N = 0` both sides are `0`, and for infinite density integral the RHS is `⊤`). In `radialSlaterN2_deficit`, strict improvement over `C` holds only when the nonradial deficit `J > 0`.
- **`boundaries`**: Does not prove the full Perdew–Sun optimal-constant conjecture (`C_pol = C_1`) or supply `OneElectronRadialCoulombBound C` at the conjectured optimum; the manuscript's sharper non-kernel-checked constant (`1.1094715`) and sharper paper-level deficit (`0.01260856` vs Lean's `1/1000`) are outside the registered Lean declarations; the `N = 2` transfer applies strictly to radially symmetric total densities with `C ≥ 27/25`.
- **`evidence`**: Primary references: Companion paper `Conjectures/PerdewSunFx/paper/main.tex` (`eq:exdef`, `eq:fxdef`, `eq:ltonefive`, `eq:n2monopole`, `eq:n2transfer`, `sec:tier3`; Zenodo DOI `10.5281/zenodo.25106406`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.Sub120.Sub120MainBound \
  PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159 PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857 PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992 \
  PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120 PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound \
  PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereMeasure PerdewSunFx.N2.sphereArea_real_univ PerdewSunFx.N2.polar_preserves PerdewSunFx.N2.integral_spherical_coordinates PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PolarTransport PerdewSunFx.N2.measurePreserving_sphereRadius PerdewSunFx.N2.measurePreserving_radius
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialVolume \
  PerdewSunFx.N2.radialVolume_ae_pos PerdewSunFx.N2.integral_radialVolume PerdewSunFx.N2.integral_norm_eq_radialVolume \
  PerdewSunFx.N2.integrable_norm_iff_radialVolume PerdewSunFx.N2.integral_sphereProbability PerdewSunFx.N2.integral_radialVolume_sphereProbability
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereProjection PerdewSunFx.N2.sphereArea_integral_inner PerdewSunFx.N2.sphereArea_map_inner
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleProjection \
  PerdewSunFx.N2.sphereProbability_integral_zonal PerdewSunFx.N2.sphereLinear_mean PerdewSunFx.N2.sphereLinear_second_moment \
  PerdewSunFx.N2.shellLinear_memLp_top PerdewSunFx.N2.dipoleProjection_orthogonal
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AngularMoments PerdewSunFx.N2.sphere_zonal_linear_moment
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PairCoordinates PerdewSunFx.N2.measurePreserving_shellPairPoint PerdewSunFx.N2.integral_shellPairPoint
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.NewtonShell PerdewSunFx.N2.sphere_shell_distance PerdewSunFx.N2.sphereArea_newton_shell PerdewSunFx.N2.sphereArea_dipole_shell
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialCoulomb PerdewSunFx.N2.sphereProbability_newton_shell PerdewSunFx.N2.lintegral_radial_coulomb PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf PerdewSunFx.N2.finiteCoulomb_radial_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellForm PerdewSunFx.N2.shellForm_integrable PerdewSunFx.N2.shellForm_symmetric PerdewSunFx.N2.shellForm_schur_add
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellL2 PerdewSunFx.N2.unitShellKernel_L2_bound PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleOperator PerdewSunFx.N2.unitShellKernel_continuous PerdewSunFx.N2.shellForm_mean_zero_dipole_add PerdewSunFx.N2.shellForm_mean_zero_dipole PerdewSunFx.N2.shellForm_covariance_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AffineResidual PerdewSunFx.N2.shell_affine_residual_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.VectorShell PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.LogRadius PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable PerdewSunFx.N2.radialDipoleTerm_ae_nonneg PerdewSunFx.N2.radial_dipole_mass_two
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellData \
  PerdewSunFx.N2.norm_blochPoint_le_one PerdewSunFx.N2.blochPoint_aestronglyMeasurable PerdewSunFx.N2.norm_shellMeanBloch_le_one \
  PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable PerdewSunFx.N2.radialNonradialDeficit_nonneg PerdewSunFx.N2.radial_spin_balance
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellEnergy PerdewSunFx.N2.spin_radial_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialSlaterN2 PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton PerdewSunFx.N2.n2_radial_exchange_monopole_split PerdewSunFx.N2.radialSlaterN2_deficit PerdewSunFx.N2.radialSlaterN2_bound
```

### SA-Conjecture-LJ8-GlobalOptimality-v1


```yaml
record_id: SA-Conjecture-LJ8-GlobalOptimality-v1
audit_kind: catalog_entry
entry_id: Conjecture-LJ8-GlobalOptimality
module: Conjectures/LJ8GlobalMin
watched_files:
  - Conjectures/LJ8GlobalMin/LJ8RigidityUniqueness.lean
  - Conjectures/LJ8GlobalMin/LJ8SoundnessKernel.lean
  - Conjectures/LJ8GlobalMin/LJ8SparseGraphExclusion.lean
  - Conjectures/LJ8GlobalMin/LJ8UpperAndSeparation.lean
  - Conjectures/LJ8GlobalMin/Main.lean
  - Conjectures/LJ8GlobalMin/DERIVATION.md
  - Conjectures/LJ8GlobalMin/README.md
  - Conjectures/LJ8GlobalMin/manifest/master_cs_localization_receipt.json
  - Conjectures/LJ8GlobalMin/manifest/master_full_lj8_report.json
  - Conjectures/LJ8GlobalMin/manifest/master_non_cs_manifest.json
  - Conjectures/LJ8GlobalMin/paper/main.tex
  - Conjectures/LJ8GlobalMin/scripts/verify_all_non_cs.py
  - Conjectures/LJ8GlobalMin/scripts/verify_cs_v5.py
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 78
audited_declarations:
  - LJ8SoundnessKernel.ljPair_eq_square
  - LJ8SoundnessKernel.ljPair_ge_neg_one
  - LJ8SoundnessKernel.ljEnergy_dilate
  - LJ8SoundnessKernel.ljEnergy_hasDerivAt_dilate_one
  - LJ8SoundnessKernel.dilation_stationary_of_isLocalExtr
  - LJ8SoundnessKernel.stationary_virial_identity
  - LJ8SoundnessKernel.ljEnergy_virial_shift
  - LJ8SoundnessKernel.edge_inner_eq_sqDist
  - LJ8SoundnessKernel.traceless_tensor_gram_sum_squares
  - LJ8SoundnessKernel.traceless_tensor_gram_psd
  - LJ8SoundnessKernel.collisionFree_iff_pair_positive
  - LJ8SoundnessKernel.lifted_tensor_entry_eq
  - LJ8SoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - LJ8SoundnessKernel.centered_gram_psd
  - LJ8SoundnessKernel.centered_gram_sqDist
  - LJ8SoundnessKernel.centered_gram_trace_sq_le
  - LJ8SoundnessKernel.sum_sqDist
  - LJ8SoundnessKernel.sum_sqDist_sq
  - LJ8SoundnessKernel.rank3_distance_moment_ineq
  - LJ8SoundnessKernel.rank3_distance_moment_ineq_eight
  - LJ8SoundnessKernel.rank3_distance_moment_ineq_seven
  - LJ8SoundnessKernel.lp_dual_certificate_sound
  - LJ8SoundnessKernel.vertex_deletion_sound
  - LJ8SoundnessKernel.ljPair_ge_neg_quarter
  - LJ8SoundnessKernel.vertex_deletion_lower_bound
  - LJ8SoundnessKernel.lj8_zero_long_pair_lower
  - LJ8SoundnessKernel.lj8_zero_long_stationary_energy_gt
  - LJ8SoundnessKernel.lj8_zero_long_stationary_excluded
  - LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound
  - LJ8UpperAndSeparation.lj8_D2d_witness_upper_bound
  - LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff
  - LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff_branches
  - LJ8UpperAndSeparation.rmin_9013_eliminates_short_weak
  - LJ8UpperAndSeparation.rmin_9013_weak_sqDist_gt
  - LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_lt_weak_root
  - LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow
  - LJ8UpperAndSeparation.ljPair_strictMonoOn
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_83647
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_8364
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6
  - LJ8UpperAndSeparation.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ8UpperAndSeparation.stationary_axial_force_balance
  - LJ8SparseGraphExclusion.TracelessCut.sound
  - LJ8SparseGraphExclusion.GramCut.sound
  - LJ8SparseGraphExclusion.RLTCut.sound
  - LJ8SparseGraphExclusion.DualLowerCertificate.sound
  - LJ8SparseGraphExclusion.FarkasCertificate.sound
  - LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_energy_gt
  - LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_excluded
  - LJ8SparseGraphExclusion.lj8_one_weak_a_minus_excluded
  - LJ8RigidityUniqueness.lj8_energy_ge_weak_edge_count
  - LJ8RigidityUniqueness.lj8_at_most_ten_weak_edges
  - LJ8RigidityUniqueness.projector_frobenius_contraction
  - LJ8RigidityUniqueness.gram_from_squared_distances
  - LJ8RigidityUniqueness.gram_frob_le_half_dist_sq
  - LJ8RigidityUniqueness.gram_diff_eq_sym_product
  - LJ8RigidityUniqueness.sym_product_frobenius_lower
  - LJ8RigidityUniqueness.frobNorm_triangle
  - LJ8RigidityUniqueness.procrustes_configuration_gram_lower
  - LJ8RigidityUniqueness.procrustes_cross_gram_square_lower
  - LJ8RigidityUniqueness.procrustes_cross_gram_lower
  - LJ8RigidityUniqueness.procrustes_midpoint_gram_lower
  - LJ8RigidityUniqueness.procrustes_displacement_bound
  - LJ8RigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - LJ8RigidityUniqueness.taylor_second_order_integral_remainder
  - LJ8RigidityUniqueness.taylor_second_order_integral_coercivity
  - LJ8RigidityUniqueness.gershgorin_posDef
  - LJ8RigidityUniqueness.sliced_hessian_strict_minimum
  - LJ8RigidityUniqueness.certificate_procrustes_constants
  - LJ8RigidityUniqueness.certificate_thirty_two_slice_weights
  - LJ8RigidityUniqueness.certificate_reference_error_margin
  - LJ8RigidityUniqueness.certificate_gram_error_margin
  - LJ8RigidityUniqueness.gram_ref_frob_le
  - LJ8RigidityUniqueness.frobNorm_of_gram_bounds
  - LJ8RigidityUniqueness.distance_error_triangle
  - LJ8RigidityUniqueness.exists_orthogonal_procrustes
  - LJ8RigidityUniqueness.gramReferenceError_eq_double_centering
  - LJ8RigidityUniqueness.lj8_global_uniqueness_assembly
```

- **`checks.symbol`**: All 78 registered FQNs resolve uniquely to public `theorem` declarations across 4 modules (`LJ8SoundnessKernel` 28, `LJ8UpperAndSeparation` 14, `LJ8SparseGraphExclusion` 8 [including the 5 standalone `*.sound` theorems `TracelessCut.sound`, `GramCut.sound`, `RLTCut.sound`, `DualLowerCertificate.sound`, and `FarkasCertificate.sound`], `LJ8RigidityUniqueness` 28), with zero `sorry`/`admit`/`axiom`/`native_decide` and 85 kernel-checked `decide +kernel` calls across 83 lines (two lines in `LJ8SparseGraphExclusion.lean:1150, 1534` contain two calls each). Core theorems cover pair-potential algebra, virial and axial identities, weak/strong branch dichotomy, rank-3 distance moments, LP/Farkas/RLT/Gram/traceless-tensor cut soundness, rational `C_s` (`E < -396429783843/20000000000`) and `D_{2d}` upper bounds, `≤ 10` weak edges, 0/1 weak-edge box exclusions, Procrustes displacement bounds, 32-slice Taylor-integral Hessian coercivity, and the headline assembly `lj8_global_uniqueness_assembly`.
- **`checks.premises`**: `lj8_global_uniqueness_assembly` assumes `hmin : globalMinimizer X`, collision-free centered candidate `Y` satisfying `ljEnergy Y ≤ energyUpper`, `gramLower (4262231/5000000) (Yᵀ * Y)`, reference-error bound, plus receipt-level hypotheses `hsep` (separation `q_ij > (9013/10000)²`), `hincident` (incident-edge filters `|S| = 1, 2, 3 → ≤ 4, 7, 9`), `hexclude` (non-`C_s` weak-graph exclusion), `hleaves` (`C_s` leaf localization), and `cert : SlicedHessianCertificate ljEnergy Y (403/10000) 32 κ` (including rigid-slice span, positive margin, and stationarity). Only rational `csConfig` (`ljEnergy csConfig < -19.82148919215 = energyUpper`, `LJ8UpperAndSeparation.lean:47`) witnesses nonemptiness of the `energyUpper` collision-free sublevel; `d2dConfig` satisfies its own separate collision-free energy bound (`< -19.76529785`, lying above `energyUpper`), and no Lean witness simultaneously instantiates the exact Krawczyk stationary point `Y`, `cert`, and minimizer existence.
- **`checks.strength`** (caveat): **Caveat**: The registered title accurately scopes the Lean development as a *conditional global-uniqueness assembly*. `lj8_global_uniqueness_assembly` proves `ljEnergy X = ljEnergy Y ∧ congruent X Y` (modulo `S_8 × E(3)`, including reflections), with neither an existence quantifier for a global minimizer nor point-group certification nor two-sided narrow energy enclosure inside Lean. `lj8_sublevel_rmin_83647` requires a 7-particle lower-bound input, while `0.9013` separation enters as a hypothesis.
- **`boundaries`**: **Disclosed external trust boundary**: existence of a collision-free global minimizer (paper compactness argument), exact Krawczyk stationary point `Y`, `C_s` symmetry, narrow energy enclosure, 36-case separation, 1,055-graph exclusion, 5,927-node localization tree, and four imported constants (`L_5, L_6, L_7`, `D_8 < 24827/10000`) are discharged outside Lean by the manuscript and exact-rational Python replay (the rational upper-bound witness `csConfig` is distinct from `Y`). In addition, `paper/main.tex` cites stale `Lean 4.34.1` (pinned repository toolchain is `v4.36.0`).
- **`evidence`**: Primary references: Companion paper `Conjectures/LJ8GlobalMin/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106408`; `DERIVATION.md` §§2, 4.2, 5; `manifest/master_full_lj8_report.json`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding or re-running the external Python replay. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8SoundnessKernel \
  LJ8SoundnessKernel.ljPair_eq_square LJ8SoundnessKernel.ljPair_ge_neg_one LJ8SoundnessKernel.ljEnergy_dilate \
  LJ8SoundnessKernel.ljEnergy_hasDerivAt_dilate_one LJ8SoundnessKernel.dilation_stationary_of_isLocalExtr LJ8SoundnessKernel.stationary_virial_identity \
  LJ8SoundnessKernel.ljEnergy_virial_shift LJ8SoundnessKernel.edge_inner_eq_sqDist LJ8SoundnessKernel.traceless_tensor_gram_sum_squares \
  LJ8SoundnessKernel.traceless_tensor_gram_psd LJ8SoundnessKernel.collisionFree_iff_pair_positive LJ8SoundnessKernel.lifted_tensor_entry_eq \
  LJ8SoundnessKernel.traceless_tensor_lifted_cut_nonneg LJ8SoundnessKernel.centered_gram_psd LJ8SoundnessKernel.centered_gram_sqDist \
  LJ8SoundnessKernel.centered_gram_trace_sq_le LJ8SoundnessKernel.sum_sqDist LJ8SoundnessKernel.sum_sqDist_sq \
  LJ8SoundnessKernel.rank3_distance_moment_ineq LJ8SoundnessKernel.rank3_distance_moment_ineq_eight LJ8SoundnessKernel.rank3_distance_moment_ineq_seven \
  LJ8SoundnessKernel.lp_dual_certificate_sound LJ8SoundnessKernel.vertex_deletion_sound LJ8SoundnessKernel.ljPair_ge_neg_quarter \
  LJ8SoundnessKernel.vertex_deletion_lower_bound LJ8SoundnessKernel.lj8_zero_long_pair_lower LJ8SoundnessKernel.lj8_zero_long_stationary_energy_gt \
  LJ8SoundnessKernel.lj8_zero_long_stationary_excluded
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation \
  LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound LJ8UpperAndSeparation.lj8_D2d_witness_upper_bound LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff \
  LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff_branches LJ8UpperAndSeparation.rmin_9013_eliminates_short_weak LJ8UpperAndSeparation.rmin_9013_weak_sqDist_gt \
  LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_lt_weak_root LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow LJ8UpperAndSeparation.ljPair_strictMonoOn \
  LJ8UpperAndSeparation.lj8_sublevel_rmin_83647 LJ8UpperAndSeparation.lj8_sublevel_rmin_8364 LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6 \
  LJ8UpperAndSeparation.ljEnergy_hasDerivAt_translateParticle_zero LJ8UpperAndSeparation.stationary_axial_force_balance
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8SparseGraphExclusion \
  LJ8SparseGraphExclusion.TracelessCut.sound LJ8SparseGraphExclusion.GramCut.sound LJ8SparseGraphExclusion.RLTCut.sound \
  LJ8SparseGraphExclusion.DualLowerCertificate.sound LJ8SparseGraphExclusion.FarkasCertificate.sound LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_energy_gt \
  LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_excluded LJ8SparseGraphExclusion.lj8_one_weak_a_minus_excluded
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness \
  LJ8RigidityUniqueness.lj8_energy_ge_weak_edge_count LJ8RigidityUniqueness.lj8_at_most_ten_weak_edges LJ8RigidityUniqueness.projector_frobenius_contraction \
  LJ8RigidityUniqueness.gram_from_squared_distances LJ8RigidityUniqueness.gram_frob_le_half_dist_sq LJ8RigidityUniqueness.gram_diff_eq_sym_product \
  LJ8RigidityUniqueness.sym_product_frobenius_lower LJ8RigidityUniqueness.frobNorm_triangle LJ8RigidityUniqueness.procrustes_configuration_gram_lower \
  LJ8RigidityUniqueness.procrustes_cross_gram_square_lower LJ8RigidityUniqueness.procrustes_cross_gram_lower LJ8RigidityUniqueness.procrustes_midpoint_gram_lower \
  LJ8RigidityUniqueness.procrustes_displacement_bound LJ8RigidityUniqueness.procrustes_orthogonal_to_rigid_motions LJ8RigidityUniqueness.taylor_second_order_integral_remainder \
  LJ8RigidityUniqueness.taylor_second_order_integral_coercivity LJ8RigidityUniqueness.gershgorin_posDef LJ8RigidityUniqueness.sliced_hessian_strict_minimum \
  LJ8RigidityUniqueness.certificate_procrustes_constants LJ8RigidityUniqueness.certificate_thirty_two_slice_weights LJ8RigidityUniqueness.certificate_reference_error_margin \
  LJ8RigidityUniqueness.certificate_gram_error_margin LJ8RigidityUniqueness.gram_ref_frob_le LJ8RigidityUniqueness.frobNorm_of_gram_bounds \
  LJ8RigidityUniqueness.distance_error_triangle LJ8RigidityUniqueness.exists_orthogonal_procrustes LJ8RigidityUniqueness.gramReferenceError_eq_double_centering \
  LJ8RigidityUniqueness.lj8_global_uniqueness_assembly
```

### SA-Conjecture-Be-IonizationBound-v1


```yaml
record_id: SA-Conjecture-Be-IonizationBound-v1
audit_kind: catalog_entry
entry_id: Conjecture-Be-IonizationBound
module: Conjectures/BeIonization
watched_files:
  - Conjectures/BeIonization/Bernstein.lean
  - Conjectures/BeIonization/HomogeneousBe7.lean
  - Conjectures/BeIonization/Main.lean
  - Conjectures/BeIonization/NeutralBeTrial.lean
  - Conjectures/BeIonization/RadialRiccati.lean
  - Conjectures/BeIonization/RiccatiData.lean
  - Conjectures/BeIonization/SpectralFramework.lean
  - Conjectures/BeIonization/DERIVATION.md
  - Conjectures/BeIonization/README.md
  - Conjectures/BeIonization/cert/homogeneous_leaves.json
  - Conjectures/BeIonization/cert/riccati_certs.json
  - Conjectures/BeIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
  - BeIonization.Bernstein.checkBernstein1D_sound
  - BeIonization.Bernstein.shiftPoly_eval
  - BeIonization.Bernstein.shiftPoly_nonneg
  - BeIonization.Bernstein.checkBernstein2D_sound
  - BeIonization.Bernstein.boxes_sound
  - BeIonization.Bernstein.checkSubdivided_sound
  - BeIonization.NeutralBeTrial.orthogonality_moments
  - BeIonization.NeutralBeTrial.orthogonality_1s_2s
  - BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq
  - BeIonization.NeutralBeTrial.neutral_be_upper_bound
  - BeIonization.HomogeneousBe7.minorant_square_nonneg
  - BeIonization.HomogeneousBe7.laplace_legendre_pair_bound
  - BeIonization.HomogeneousBe7.cauchy_pair_bound
  - BeIonization.HomogeneousBe7.constant_screen_ge_seven
  - BeIonization.RadialRiccati.riccatiCertValid_of_check
  - BeIonization.RiccatiData.certS0_valid
  - BeIonization.RiccatiData.certS1_valid
  - BeIonization.RiccatiData.certS2_valid
  - BeIonization.RiccatiData.certP0_valid
  - BeIonization.be_nonbinding_ge_seven
  - BeIonization.be_nonbinding_seven
  - BeIonization.be_nonbinding_eight
  - BeIonization.be_ionization_bound_le_six
```

- **`checks.symbol`**: All 23 registered FQNs resolve uniquely to public theorems across 6 modules (`Bernstein` 6, `NeutralBeTrial` 4, `HomogeneousBe7` 4, `RadialRiccati` 1, `RiccatiData` 4, `Main` 4; `SpectralFramework.lean` defines the interface with 0 registered theorems, and `RiccatiData.lean` contains 12 unregistered numerical projection helpers), with zero `sorry`/`admit`/`axiom`/`native_decide` and 15 `decide +kernel` checks. 19 registered theorems are unconditional (1D/2D Bernstein soundness, `1s²2s²` Slater–Condon bound `≤ -289/20`, 11-leaf minorant and `4N/7` constant-screen bound for all `N ≥ 7`, Riccati checker soundness, and 4 certified Riccati supersolutions `certS0/S1/S2/P0_valid`); 4 headline theorems in `Main.lean` (`be_nonbinding_ge_seven`, `be_nonbinding_seven`, `be_nonbinding_eight`, `be_ionization_bound_le_six`) assemble the bound `N_c(4) ≤ 6`.
- **`checks.premises`**: All 4 headline theorems in `Main.lean` quantify over `M : AtomicSpectralModel` (`SpectralFramework.lean`, 5 fields: `hvz_mono`, `rayleigh_ritz_1s2_2s2`, `quadratic_removal_constant_screen` encoding the many-body removal + Pauli/Ky Fan counting step, `radial_index_mono_ell`, and `riccati_supersolution` mapping `RiccatiCertValid c` to `radialNegIndex c.ℓ c.τ ≤ #cuts`). Concrete unconditional inputs feed `-289/20`, thresholds `-102/25, -81/100, -2/5`, and margin `+49/200`. **No `Nonempty AtomicSpectralModel` witness exists in Lean** at `620b4b4b`.
- **`checks.strength`** (caveat): **Caveat**: The finite-dimensional layer (19 theorems: Bernstein, Slater–Condon trial arithmetic, 11-leaf screen, and 4 kernel-checked Riccati certificates) is genuinely proved unconditionally; however, the 4 headline theorems are conditional on `AtomicSpectralModel` whose analytic fields (`quadratic_removal_constant_screen` and `riccati_supersolution`) are proved only in the companion manuscript and have no Lean inhabitant. `be_ionization_bound_le_six` proves `E N < E (N - 1) → N ≤ 6` (one-way upper bound; `N = 5, 6` remain open).
- **`boundaries`**: **Disclosed conditional spectral interface**: the `N`-electron Coulomb operator `H_{N,4}`, HVZ monotonicity, min–max/Pauli/Ky Fan removal, and Sturm comparison are not formalized in Lean (as stated in the registry title, `README.md`, and `paper/main.tex`). In `DERIVATION.md` lines 16–19, the `cert*_valid` entries are summarized by their negative-index consequences, which actually require composing with `M.riccati_supersolution`. `E(0) = 0` appears in comments rather than as a structure field. `paper/main.tex` cites stale `Lean 4.34.1` (`v4.36.0` pinned).
- **`evidence`**: Primary references: Companion paper `Conjectures/BeIonization/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106414`; `DERIVATION.md` §§2, 4.5, 5; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.Bernstein \
  BeIonization.Bernstein.checkBernstein1D_sound BeIonization.Bernstein.shiftPoly_eval BeIonization.Bernstein.shiftPoly_nonneg \
  BeIonization.Bernstein.checkBernstein2D_sound BeIonization.Bernstein.boxes_sound BeIonization.Bernstein.checkSubdivided_sound
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.NeutralBeTrial BeIonization.NeutralBeTrial.orthogonality_moments BeIonization.NeutralBeTrial.orthogonality_1s_2s BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq BeIonization.NeutralBeTrial.neutral_be_upper_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.HomogeneousBe7 BeIonization.HomogeneousBe7.minorant_square_nonneg BeIonization.HomogeneousBe7.laplace_legendre_pair_bound BeIonization.HomogeneousBe7.cauchy_pair_bound BeIonization.HomogeneousBe7.constant_screen_ge_seven
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.RadialRiccati BeIonization.RadialRiccati.riccatiCertValid_of_check
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.RiccatiData BeIonization.RiccatiData.certS0_valid BeIonization.RiccatiData.certS1_valid BeIonization.RiccatiData.certS2_valid BeIonization.RiccatiData.certP0_valid
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.Main BeIonization.be_nonbinding_ge_seven BeIonization.be_nonbinding_seven BeIonization.be_nonbinding_eight BeIonization.be_ionization_bound_le_six
```

### SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1


```yaml
record_id: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1
audit_kind: catalog_entry
entry_id: Conjecture-Muller-AtomicQ2-PowerThreshold
module: Conjectures/MullerQ2Atomic
watched_files:
  - Conjectures/MullerQ2Atomic/CHFContinuumDisproof.lean
  - Conjectures/MullerQ2Atomic/Main.lean
  - Conjectures/MullerQ2Atomic/MullerQ2NeonContinuum.lean
  - Conjectures/MullerQ2Atomic/MullerQ2ShellMechanism.lean
  - Conjectures/MullerQ2Atomic/PowerFunctionalSharpThreshold.lean
  - Conjectures/MullerQ2Atomic/DERIVATION.md
  - Conjectures/MullerQ2Atomic/README.md
  - Conjectures/MullerQ2Atomic/paper/main.tex
  - Conjectures/MullerQ2Atomic/paper/sections/01_introduction.tex
  - Conjectures/MullerQ2Atomic/paper/sections/02_setting.tex
  - Conjectures/MullerQ2Atomic/paper/sections/03_mechanism.tex
  - Conjectures/MullerQ2Atomic/paper/sections/04_main_theorem.tex
  - Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex
  - Conjectures/MullerQ2Atomic/paper/sections/06_power.tex
  - Conjectures/MullerQ2Atomic/paper/sections/07_verification.tex
  - Conjectures/MullerQ2Atomic/paper/sections/08_exploratory.tex
  - Conjectures/MullerQ2Atomic/paper/sections/09_discussion.tex
  - Conjectures/MullerQ2Atomic/paper/sections/10_ai_disclosure.tex
  - Conjectures/MullerQ2Atomic/paper/sections/11_data_availability.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 149
audited_declarations:
  - MullerQ2ShellMechanism.mp2Monopole_eq
  - MullerQ2ShellMechanism.mullerMonopole_square
  - MullerQ2ShellMechanism.mullerMonopole_lower
  - MullerQ2ShellMechanism.mullerMonopoleOpt_eq
  - MullerQ2ShellMechanism.mullerMonopole_minimum
  - MullerQ2ShellMechanism.monopole_muller_minus_mp2
  - MullerQ2ShellMechanism.monopole_gap_zero_at_K1
  - MullerQ2ShellMechanism.monopole_gap_pos_of_two_le
  - MullerQ2ShellMechanism.monopole_mp2_ratio
  - MullerQ2ShellMechanism.resolvent_identity
  - MullerQ2ShellMechanism.resolvent_residual_upper
  - MullerQ2ShellMechanism.resolvent_muller_lower
  - MullerQ2ShellMechanism.sylvester_equation
  - MullerQ2ShellMechanism.sylvester_minimum
  - MullerQ2ShellMechanism.sylvester_posSemidef
  - MullerQ2ShellMechanism.centrifugal_comparison
  - MullerQ2ShellMechanism.high_l_telescoping
  - MullerQ2ShellMechanism.high_l_sum_bound
  - MullerQ2ShellMechanism.hydrogenic_slater_condon_table
  - MullerQ2ShellMechanism.mullerN2Core_eq
  - MullerQ2ShellMechanism.neon_closed_shell_agrees
  - MullerQ2ShellMechanism.neon_first_order_energy_exact
  - MullerQ2ShellMechanism.neon_zeroth_order_energy_exact
  - MullerQ2ShellMechanism.li_fci_levels_exact
  - MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal
  - MullerQ2ShellMechanism.li_fci_energy_exact
  - MullerQ2ShellMechanism.li_fci_ground_energy
  - MullerQ2ShellMechanism.li_muller_strictly_below_fci
  - CHFContinuumDisproof.occupation_split
  - CHFContinuumDisproof.occupation_polynomial
  - CHFContinuumDisproof.occupation_le_sqrt
  - CHFContinuumDisproof.finite_rank_functional_ordering
  - CHFContinuumDisproof.single_site_self_interaction
  - CHFContinuumDisproof.single_site_self_interaction_neg
  - CHFContinuumDisproof.ims_gradient_identity
  - CHFContinuumDisproof.ims_differentiated_partition
  - CHFContinuumDisproof.ims_trigonometric_gradient
  - CHFContinuumDisproof.ims_trigonometric_partition_derivatives
  - CHFContinuumDisproof.ims_pointwise_quadratic_form
  - CHFContinuumDisproof.hydrogen_ims_lower
  - CHFContinuumDisproof.ims_integrated_quadratic_form
  - CHFContinuumDisproof.hydrogen_radial_moment
  - CHFContinuumDisproof.hydrogen_1s_direct_radial_integral
  - CHFContinuumDisproof.hydrogen_transition_radial_integral
  - CHFContinuumDisproof.sto_spin_trial_expansion
  - CHFContinuumDisproof.sto_trial_formula
  - CHFContinuumDisproof.sto_trial_strict_upper
  - CHFContinuumDisproof.pi_lt_twenty_two_sevenths
  - CHFContinuumDisproof.ims_rational_lower
  - CHFContinuumDisproof.sto_ims_gap_20
  - CHFContinuumDisproof.sto_ims_gap_24
  - CHFContinuumDisproof.sto_ims_gap_32
  - CHFContinuumDisproof.sto_ims_gap_48
  - CHFContinuumDisproof.sto_ims_gap_64
  - CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof
  - CHFContinuumDisproof.chf_h2plus_continuum_at_twenty
  - CHFContinuumDisproof.hydrogen_trial_expansion
  - CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper
  - CHFContinuumDisproof.neutral_hydrogen_exact_ground
  - CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof
  - CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral
  - CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral
  - CHFContinuumDisproof.exp_neg_nat_upper
  - CHFContinuumDisproof.hydrogen_cutoff_tail_bounds
  - CHFContinuumDisproof.hydrogen_cutoff_errors
  - CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth
  - CHFContinuumDisproof.hydrogen_cutoff_exchange_lower
  - CHFContinuumDisproof.cutoff_hydrogen_site_upper
  - CHFContinuumDisproof.neutral_h2_intersite_kernel
  - CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof
  - CHFContinuumDisproof.neutral_h2_gap_positive
  - PowerFunctionalSharpThreshold.power_young_minimum
  - PowerFunctionalSharpThreshold.power_young_scaled
  - PowerFunctionalSharpThreshold.chf_rounding_strict
  - PowerFunctionalSharpThreshold.chf_rounding_nonneg
  - PowerFunctionalSharpThreshold.low_energy_excess
  - PowerFunctionalSharpThreshold.tail_power_trace
  - PowerFunctionalSharpThreshold.leading_two_trace_bound
  - PowerFunctionalSharpThreshold.chf_correction_trace_weights
  - PowerFunctionalSharpThreshold.power_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.chf_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.pair_coupling_radial_formula
  - PowerFunctionalSharpThreshold.pair_drop_exact
  - PowerFunctionalSharpThreshold.rayleigh_quotient_drop
  - PowerFunctionalSharpThreshold.hf_square_completion
  - PowerFunctionalSharpThreshold.radial_response_slope_upper
  - PowerFunctionalSharpThreshold.hf_reference_lower_scaled
  - PowerFunctionalSharpThreshold.centered_rayleigh_quotient
  - PowerFunctionalSharpThreshold.two_determinant_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf
  - PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty
  - PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof
  - PowerFunctionalSharpThreshold.power_functional_alpha_one
  - PowerFunctionalSharpThreshold.chf_he_like_gap_positive
  - PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters
  - PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths
  - PowerFunctionalSharpThreshold.power_gap_positive
  - MullerQ2NeonContinuum.loss_constants
  - MullerQ2NeonContinuum.offset_constants
  - MullerQ2NeonContinuum.spectral_gap
  - MullerQ2NeonContinuum.shifted_kinetic_form
  - MullerQ2NeonContinuum.localization_norms
  - MullerQ2NeonContinuum.trace_sqrt_bound
  - MullerQ2NeonContinuum.core_coulomb
  - MullerQ2NeonContinuum.prelocalization
  - MullerQ2NeonContinuum.prelocalization_quadratic
  - MullerQ2NeonContinuum.localized_quadratic_loss
  - MullerQ2NeonContinuum.localized_spectral_cut
  - MullerQ2NeonContinuum.rounding
  - MullerQ2NeonContinuum.rounding_angular_multiplicities
  - MullerQ2NeonContinuum.rounding_norms
  - MullerQ2NeonContinuum.exchange_monotonicity
  - MullerQ2NeonContinuum.virtual_projection_identity
  - MullerQ2NeonContinuum.virtual_projection
  - MullerQ2NeonContinuum.virtual_remainder
  - MullerQ2NeonContinuum.virtual_square_completion
  - MullerQ2NeonContinuum.singles_projection_identity
  - MullerQ2NeonContinuum.singles_projection
  - MullerQ2NeonContinuum.singles_remainder
  - MullerQ2NeonContinuum.singles_square_completion
  - MullerQ2NeonContinuum.angular_tail_constant
  - MullerQ2NeonContinuum.angular_tail_sum
  - MullerQ2NeonContinuum.muller_sturmian_offsets
  - MullerQ2NeonContinuum.muller_angular_tail
  - MullerQ2NeonContinuum.muller_lower_scaled
  - MullerQ2NeonContinuum.shifted_ten_electron_form
  - MullerQ2NeonContinuum.exact_trial_interaction_bound
  - MullerQ2NeonContinuum.ten_electron_pair_bound
  - MullerQ2NeonContinuum.trial_receipt_constants
  - MullerQ2NeonContinuum.exact_trial_certificate
  - MullerQ2NeonContinuum.trial_rayleigh_identity
  - MullerQ2NeonContinuum.normalized_offset_upper
  - MullerQ2NeonContinuum.exact_trial_rayleigh_upper
  - MullerQ2NeonContinuum.NeonContinuumModel.muller_lower
  - MullerQ2NeonContinuum.NeonContinuumModel.exact_upper
  - MullerQ2NeonContinuum.finite_charge_cutoff
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic
  - MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

- **`checks.symbol`**: All 149 registered FQNs resolve uniquely to public theorems across 4 modules (`MullerQ2ShellMechanism` 28, `CHFContinuumDisproof` 43, `PowerFunctionalSharpThreshold` 35, `MullerQ2NeonContinuum` 43), with zero `sorry`/`admit`/`axiom`/`native_decide` and 1 `decide +kernel` check. Formalized content covers the shell monopole gap `K(K - 1) F_0² / Δ`, molecular/atomic CHF upper-bound disproofs (`H_2^+`, neutral `H`, `H_2` at discrete `R ∈ {20, 24, 32, 48, 64}` and `R = 200000`), He-like CHF lower-bound disproof (`Z ≥ 57397`, gap `392/43046721`), power-functional violation for `1/2 < α < 1` above `chargeThreshold α` (and `α = 1`, `3/4`, `2/3`, `3/5`), and the neon-like `q = 2` Müller lower-bound counterexample for `Z ≥ 933,035,176,847` (`gap_cert > 6484/10⁶`).
- **`checks.premises`**: All continuum disproofs consume abstract interfaces: `NeonContinuumModel` (spherical averaging, low-energy quadratic forms, Coulomb bounds, 105-digit Sturmian endpoint data, exact trial norm/energy decompositions), `HydrogenIMSData`/`HydrogenSTOData` (plus `BddBelow`), and `HeLikeContinuumModel` (HF/CHF/power projections, monotonicity, Fock/pair bounds). Synthetic witnesses (`neon_continuum_model_nonvacuous` using `Unit/Unit/Bool` for `Z ≥ 10⁶` and `heLikeContinuumModel_nonempty` using `Unit/Unit/ℝ` for `Z ≥ 256`) establish formal consistency of the interfaces only—not physical realization of 10-electron/2-electron Coulomb states or molecular IMS/STO data.
- **`checks.strength`** (`needs_revision`): **`needs_revision` (documentary/catalog wording; 0 broken Lean proofs)**: All 149 Lean proofs compile cleanly and verify their stated conditional inequalities, but two public prose/catalog precision catches require revision before `v2` re-audit: (1) **Catalog title & `PAPERS.md` overbroad phrasing** (`formalization.yaml`, `PAPERS.md:34`): after qualifying the neon-like Müller counterexample as conditional, the title appends "*plus the two-sided CHF disproof and the sharp power-functional exponent `alpha_c = 1/2`*" without stating that both are likewise conditional on continuum-model interfaces and that sharpness at `α = 1/2` relies on the external Frank–Lieb–Seiringer–Siedentop (2007) Proposition 12 (`EPower(1/2) ≤ Eexact`, not proved in Lean; indeed `heLikeContinuumModel_nonempty` at `PowerFunctionalSharpThreshold.lean:774–790` sets `power ≡ ref` while `exactEnergy 1 = ref - t · pairCoupling < ref`, directly violating the physical `α = 1/2` endpoint); (2) **Physical explanation error (`paper/sections/05_chf.tex:58–60`)**: states "*There is no spatial overlap and no off-centre exchange*", whereas two-center hydrogenic `1s` spatial orbitals remain strictly positive everywhere (spatial overlap is nonzero; cross-center exchange vanishes due to **opposite-spin** spin-orbital orthogonality).
- **`boundaries`**: **Actionable revision items**: (i) qualify the two-sided CHF disproof and power-functional violation in `formalization.yaml` and `PAPERS.md` as conditional on their continuum interfaces and cite FLSS (2007) Prop. 12 as the external `α = 1/2` endpoint; (ii) fix the "no spatial overlap" wording in `Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex:58–60` to opposite-spin spin-orbital orthogonality; (iii) update stale `Lean v4.34.1` strings in `07_verification.tex` and `11_data_availability.tex` to `v4.36.0`. Additional caveats: `Z_0 = 933,035,176,847` is asymptotic; discrete `H_2^+` certificates cover `R ∈ {20, 24, 32, 48, 64}` (not all `R ≥ 19`); 105-digit Sturmian endpoints and floating-point matrix checks are external inputs.
- **`evidence`**: Primary references: Companion paper `Conjectures/MullerQ2Atomic/paper/main.tex` and `sections/01–11*.tex` (Zenodo DOI `10.5281/zenodo.25106416`); Frank, Lieb, Seiringer & Siedentop (2007), Prop. 12. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2ShellMechanism \
  MullerQ2ShellMechanism.mp2Monopole_eq MullerQ2ShellMechanism.mullerMonopole_square MullerQ2ShellMechanism.mullerMonopole_lower \
  MullerQ2ShellMechanism.mullerMonopoleOpt_eq MullerQ2ShellMechanism.mullerMonopole_minimum MullerQ2ShellMechanism.monopole_muller_minus_mp2 \
  MullerQ2ShellMechanism.monopole_gap_zero_at_K1 MullerQ2ShellMechanism.monopole_gap_pos_of_two_le MullerQ2ShellMechanism.monopole_mp2_ratio \
  MullerQ2ShellMechanism.resolvent_identity MullerQ2ShellMechanism.resolvent_residual_upper MullerQ2ShellMechanism.resolvent_muller_lower \
  MullerQ2ShellMechanism.sylvester_equation MullerQ2ShellMechanism.sylvester_minimum MullerQ2ShellMechanism.sylvester_posSemidef \
  MullerQ2ShellMechanism.centrifugal_comparison MullerQ2ShellMechanism.high_l_telescoping MullerQ2ShellMechanism.high_l_sum_bound \
  MullerQ2ShellMechanism.hydrogenic_slater_condon_table MullerQ2ShellMechanism.mullerN2Core_eq MullerQ2ShellMechanism.neon_closed_shell_agrees \
  MullerQ2ShellMechanism.neon_first_order_energy_exact MullerQ2ShellMechanism.neon_zeroth_order_energy_exact MullerQ2ShellMechanism.li_fci_levels_exact \
  MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal MullerQ2ShellMechanism.li_fci_energy_exact MullerQ2ShellMechanism.li_fci_ground_energy \
  MullerQ2ShellMechanism.li_muller_strictly_below_fci
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.CHFContinuumDisproof \
  CHFContinuumDisproof.occupation_split CHFContinuumDisproof.occupation_polynomial CHFContinuumDisproof.occupation_le_sqrt \
  CHFContinuumDisproof.finite_rank_functional_ordering CHFContinuumDisproof.single_site_self_interaction CHFContinuumDisproof.single_site_self_interaction_neg \
  CHFContinuumDisproof.ims_gradient_identity CHFContinuumDisproof.ims_differentiated_partition CHFContinuumDisproof.ims_trigonometric_gradient \
  CHFContinuumDisproof.ims_trigonometric_partition_derivatives CHFContinuumDisproof.ims_pointwise_quadratic_form CHFContinuumDisproof.hydrogen_ims_lower \
  CHFContinuumDisproof.ims_integrated_quadratic_form CHFContinuumDisproof.hydrogen_radial_moment CHFContinuumDisproof.hydrogen_1s_direct_radial_integral \
  CHFContinuumDisproof.hydrogen_transition_radial_integral CHFContinuumDisproof.sto_spin_trial_expansion CHFContinuumDisproof.sto_trial_formula \
  CHFContinuumDisproof.sto_trial_strict_upper CHFContinuumDisproof.pi_lt_twenty_two_sevenths CHFContinuumDisproof.ims_rational_lower \
  CHFContinuumDisproof.sto_ims_gap_20 CHFContinuumDisproof.sto_ims_gap_24 CHFContinuumDisproof.sto_ims_gap_32 \
  CHFContinuumDisproof.sto_ims_gap_48 CHFContinuumDisproof.sto_ims_gap_64 CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof \
  CHFContinuumDisproof.chf_h2plus_continuum_at_twenty CHFContinuumDisproof.hydrogen_trial_expansion CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper \
  CHFContinuumDisproof.neutral_hydrogen_exact_ground CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral \
  CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral CHFContinuumDisproof.exp_neg_nat_upper CHFContinuumDisproof.hydrogen_cutoff_tail_bounds \
  CHFContinuumDisproof.hydrogen_cutoff_errors CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth CHFContinuumDisproof.hydrogen_cutoff_exchange_lower \
  CHFContinuumDisproof.cutoff_hydrogen_site_upper CHFContinuumDisproof.neutral_h2_intersite_kernel CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof \
  CHFContinuumDisproof.neutral_h2_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.PowerFunctionalSharpThreshold \
  PowerFunctionalSharpThreshold.power_young_minimum PowerFunctionalSharpThreshold.power_young_scaled PowerFunctionalSharpThreshold.chf_rounding_strict \
  PowerFunctionalSharpThreshold.chf_rounding_nonneg PowerFunctionalSharpThreshold.low_energy_excess PowerFunctionalSharpThreshold.tail_power_trace \
  PowerFunctionalSharpThreshold.leading_two_trace_bound PowerFunctionalSharpThreshold.chf_correction_trace_weights PowerFunctionalSharpThreshold.power_natural_orbital_rounding \
  PowerFunctionalSharpThreshold.chf_natural_orbital_rounding PowerFunctionalSharpThreshold.pair_coupling_radial_formula PowerFunctionalSharpThreshold.pair_drop_exact \
  PowerFunctionalSharpThreshold.rayleigh_quotient_drop PowerFunctionalSharpThreshold.hf_square_completion PowerFunctionalSharpThreshold.radial_response_slope_upper \
  PowerFunctionalSharpThreshold.hf_reference_lower_scaled PowerFunctionalSharpThreshold.centered_rayleigh_quotient PowerFunctionalSharpThreshold.two_determinant_reference_upper \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty \
  PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof PowerFunctionalSharpThreshold.power_functional_alpha_one PowerFunctionalSharpThreshold.chf_he_like_gap_positive \
  PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds \
  PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths PowerFunctionalSharpThreshold.power_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.loss_constants MullerQ2NeonContinuum.offset_constants MullerQ2NeonContinuum.spectral_gap \
  MullerQ2NeonContinuum.shifted_kinetic_form MullerQ2NeonContinuum.localization_norms MullerQ2NeonContinuum.trace_sqrt_bound \
  MullerQ2NeonContinuum.core_coulomb MullerQ2NeonContinuum.prelocalization MullerQ2NeonContinuum.prelocalization_quadratic \
  MullerQ2NeonContinuum.localized_quadratic_loss MullerQ2NeonContinuum.localized_spectral_cut MullerQ2NeonContinuum.rounding \
  MullerQ2NeonContinuum.rounding_angular_multiplicities MullerQ2NeonContinuum.rounding_norms MullerQ2NeonContinuum.exchange_monotonicity \
  MullerQ2NeonContinuum.virtual_projection_identity MullerQ2NeonContinuum.virtual_projection MullerQ2NeonContinuum.virtual_remainder \
  MullerQ2NeonContinuum.virtual_square_completion MullerQ2NeonContinuum.singles_projection_identity MullerQ2NeonContinuum.singles_projection \
  MullerQ2NeonContinuum.singles_remainder MullerQ2NeonContinuum.singles_square_completion MullerQ2NeonContinuum.angular_tail_constant \
  MullerQ2NeonContinuum.angular_tail_sum MullerQ2NeonContinuum.muller_sturmian_offsets MullerQ2NeonContinuum.muller_angular_tail \
  MullerQ2NeonContinuum.muller_lower_scaled MullerQ2NeonContinuum.shifted_ten_electron_form MullerQ2NeonContinuum.exact_trial_interaction_bound \
  MullerQ2NeonContinuum.ten_electron_pair_bound MullerQ2NeonContinuum.trial_receipt_constants MullerQ2NeonContinuum.exact_trial_certificate \
  MullerQ2NeonContinuum.trial_rayleigh_identity MullerQ2NeonContinuum.normalized_offset_upper MullerQ2NeonContinuum.exact_trial_rayleigh_upper \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower MullerQ2NeonContinuum.NeonContinuumModel.exact_upper MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

### SA-Conjecture-2DLJ5to7-GlobalOptimality-v1


```yaml
record_id: SA-Conjecture-2DLJ5to7-GlobalOptimality-v1
audit_kind: catalog_entry
entry_id: Conjecture-2DLJ5to7-GlobalOptimality
module: Conjectures/MorseAnd2DLJ
watched_files:
  - Conjectures/MorseAnd2DLJ/GeneralRigidityUniqueness.lean
  - Conjectures/MorseAnd2DLJ/GeneralSoundnessKernel.lean
  - Conjectures/MorseAnd2DLJ/LJ2DSeparationAndWitness.lean
  - Conjectures/MorseAnd2DLJ/Main.lean
  - Conjectures/MorseAnd2DLJ/MorseSeparationAndTransition.lean
  - Conjectures/MorseAnd2DLJ/DERIVATION.md
  - Conjectures/MorseAnd2DLJ/README.md
  - Conjectures/MorseAnd2DLJ/certificates/manifest.json
  - Conjectures/MorseAnd2DLJ/certificates/master_lj2d_4_7_report.json
  - Conjectures/MorseAnd2DLJ/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 106
audited_declarations:
  - GeneralSoundnessKernel.edge_inner_eq_sqDist
  - GeneralSoundnessKernel.traceless_tensor_gram_sum_squares
  - GeneralSoundnessKernel.traceless_tensor_gram_psd
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3
  - GeneralSoundnessKernel.lifted_tensor_entry_eq
  - GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - GeneralSoundnessKernel.centered_gram_psd
  - GeneralSoundnessKernel.centered_gram_sqDist
  - GeneralSoundnessKernel.centered_gram_eq_double_centered
  - GeneralSoundnessKernel.double_centered_distance_psd
  - GeneralSoundnessKernel.centered_gram_trace_sq_le
  - GeneralSoundnessKernel.sum_sqDist
  - GeneralSoundnessKernel.sum_sqDist_sq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.shor_lift_psd
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound
  - GeneralSoundnessKernel.farkas_infeasibility_sound
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual
  - GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual
  - GeneralSoundnessKernel.unordered_pairs_card
  - GeneralSoundnessKernel.energy_ge_weak_edge_count
  - GeneralSoundnessKernel.weak_edge_count_le
  - GeneralSoundnessKernel.retained_pairs_card
  - GeneralSoundnessKernel.incident_pairs_card
  - GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
  - GeneralRigidityUniqueness.projector_frobenius_contraction
  - GeneralRigidityUniqueness.gram_from_squared_distances
  - GeneralRigidityUniqueness.gram_frob_le_half_dist_sq
  - GeneralRigidityUniqueness.gram_diff_eq_sym_product
  - GeneralRigidityUniqueness.sym_product_frobenius_lower
  - GeneralRigidityUniqueness.procrustes_configuration_gram_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_square_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_lower
  - GeneralRigidityUniqueness.procrustes_midpoint_gram_lower
  - GeneralRigidityUniqueness.procrustes_displacement_bound
  - GeneralRigidityUniqueness.orthogonal_group_isCompact
  - GeneralRigidityUniqueness.exists_orthogonal_procrustes
  - GeneralRigidityUniqueness.procrustes_cross_posSemidef
  - GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - GeneralRigidityUniqueness.procrustes_gram_bound
  - GeneralRigidityUniqueness.procrustes_displacement_le_gram_error
  - GeneralRigidityUniqueness.centered_center
  - GeneralRigidityUniqueness.gram_center
  - GeneralRigidityUniqueness.procrustes_glue_of_gram_bound
  - GeneralRigidityUniqueness.congruent_collisionFree
  - GeneralRigidityUniqueness.procrustes_glue_of_distance_bound
  - GeneralRigidityUniqueness.pairEnergy_symmetryInvariant
  - GeneralRigidityUniqueness.taylor_second_order_integral_remainder
  - GeneralRigidityUniqueness.taylor_second_order_integral_coercivity
  - GeneralRigidityUniqueness.gershgorin_lower_bound
  - GeneralRigidityUniqueness.gershgorin_posDef
  - GeneralRigidityUniqueness.sliced_hessian_integral_coercivity
  - GeneralRigidityUniqueness.sliced_hessian_strict_minimum
  - GeneralRigidityUniqueness.isOpen_collisionFree
  - GeneralRigidityUniqueness.congruent_globalMinimizer
  - GeneralRigidityUniqueness.global_minimizer_stationary
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
  - LJ2DSeparationAndWitness.ljPair_ge_neg_one
  - LJ2DSeparationAndWitness.ljPair_strictAntiOn
  - LJ2DSeparationAndWitness.ljPair_strictMonoOn
  - LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff
  - LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches
  - LJ2DSeparationAndWitness.ljPair_eliminates_short_weak
  - LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique
  - LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
  - LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound
  - LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin
  - LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance
  - LJ2DSeparationAndWitness.lj2d_stationary_virial_zero
  - LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
  - MorseSeparationAndTransition.morsePair_ge_neg_one
  - MorseSeparationAndTransition.morsePair_eq_neg_one_iff
  - MorseSeparationAndTransition.morsePair_strictAntiOn
  - MorseSeparationAndTransition.morsePair_strictMonoOn
  - MorseSeparationAndTransition.morseU_sq_hasDerivAt
  - MorseSeparationAndTransition.morseU_sq_second_deriv
  - MorseSeparationAndTransition.morseU_sq_second_deriv_pos
  - MorseSeparationAndTransition.morseU_sq_strictConvexOn
  - MorseSeparationAndTransition.exp_taylor_lower_bound
  - MorseSeparationAndTransition.exp_taylor_upper_bound
  - MorseSeparationAndTransition.morse4_global_min_and_unique
  - MorseSeparationAndTransition.morse4_tetrahedron_attains
  - MorseSeparationAndTransition.morse_sublevel_star_budget_rmin
  - MorseSeparationAndTransition.morse_stationary_virial_zero
  - MorseSeparationAndTransition.morse_stationary_axial_force_balance
  - MorseSeparationAndTransition.morse8_witnesses_collisionFree
  - MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound
  - MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound
  - MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs
  - MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d
  - MorseSeparationAndTransition.exists_morse8_energy_crossover
  - MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs
  - MorseSeparationAndTransition.morse8_structural_phase_transition
```

- **`checks.symbol`**: All 106 registered FQNs resolve uniquely to public theorems across 4 modules (`GeneralSoundnessKernel` 31, `GeneralRigidityUniqueness` 33, `LJ2DSeparationAndWitness` 19, `MorseSeparationAndTransition` 23), with zero `sorry`/`admit`/`axiom`/`native_decide` and 10 `decide +kernel` checks. Unconditional Lean results include 2D `LJ_3` global optimality/uniqueness (`E ≥ -3`), 3D `Morse_4` global optimality/uniqueness (`E ≥ -6` for all `ρ > 0`), rational witness upper bounds for 2D `LJ_4..8` (including centered-hexagon `LJ_7 < -12.5348665`), rank-`d` moment/LP-SDP/Farkas soundness, Procrustes and Taylor-integral coercivity, and fixed-configuration `Morse_8` energy reversal/crossover; conditional Lean results include `global_optimality_and_uniqueness_assembly`, `global_optimality_and_uniqueness_of_stationary_gluing`, and `morse8_structural_phase_transition`.
- **`checks.premises`**: `global_optimality_and_uniqueness_assembly` consumes collision-free stationary `Y`, symmetry invariance, `E Y ≤ U`, `SlicedHessianCertificate`, weak-graph partition (`hpartition`), exclusion (`hexclude`), and rigid-slice gluing (`hglue`); the stationary-gluing variant adds attainment and differentiability. Concrete per-`N` (`N = 5, 6, 7`) certificates are not instantiated in Lean (discharged externally by solver-free Python replay of 198 SHA-256-locked certificates). `morse8_structural_phase_transition` assumes every global minimizer at `ρ = 3` (resp. `6`) lies within squared-distance error `ε < 1/2` of the `D_{2d}` (resp. `C_s`) witness.
- **`checks.strength`** (`needs_revision`): **`needs_revision` (manuscript prose precision; 0 broken Lean proofs)**: The registry title accurately scopes the Lean suite as a conditional assembly, and all 106 Lean theorems are sound, but two manuscript wording overstatements require correction before `v2` re-audit: (1) **Abstract point-group overclaim (`paper/main.tex:78`)**: labels the unique global minimizers of `LJ_5` and `LJ_6` as `C_s` without qualification, whereas the body (`main.tex:268, 282, 304`) restricts `C_s` to the reference geometry and `certificates/master_lj2d_4_7_report.json` records `levels.5.point_group = null` and `levels.6.point_group = null` (only `levels.7.point_group = "C6v"` is certified); (2) **Overbroad `CollisionFree` quantifier claim (`paper/main.tex:605`)**: states that *every* energy, separation, rigidity, and uniqueness theorem across the three Layer A files restricts quantification strictly to `CollisionFree X`, whereas abstract theorems such as `GeneralRigidityUniqueness.sliced_hessian_strict_minimum` (`GeneralRigidityUniqueness.lean:1074`) are stated for an abstract `E` and slice without a `CollisionFree` parameter.
- **`boundaries`**: **Actionable revision items**: (i) qualify `paper/main.tex:78` so `C_s` for `LJ_5`/`LJ_6` refers to the reference geometry (matching the body and `master_lj2d_4_7_report.json`); (ii) narrow `paper/main.tex:605` so `CollisionFree` is attributed to configuration-level global-extremum, assembly, and separation theorems rather than every rigidity lemma; (iii) update stale `Lean 4.34.1` strings in `paper/main.tex` to `v4.36.0`. Additional caveats: the paper's "83 public theorems" counts the 3 planar modules (`31 + 33 + 19`), excluding the 23 Morse declarations; `N = 5, 6, 7` global optimality and exact `E_7^* = -149827467/11952857` rely on the external 198-certificate Python replay.
- **`evidence`**: Primary references: Companion paper `Conjectures/MorseAnd2DLJ/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106421`; `DERIVATION.md`; `certificates/master_lj2d_4_7_report.json`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding or re-running the external Python replay. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel \
  GeneralSoundnessKernel.edge_inner_eq_sqDist GeneralSoundnessKernel.traceless_tensor_gram_sum_squares GeneralSoundnessKernel.traceless_tensor_gram_psd \
  GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2 GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3 GeneralSoundnessKernel.lifted_tensor_entry_eq \
  GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg GeneralSoundnessKernel.centered_gram_psd GeneralSoundnessKernel.centered_gram_sqDist \
  GeneralSoundnessKernel.centered_gram_eq_double_centered GeneralSoundnessKernel.double_centered_distance_psd GeneralSoundnessKernel.centered_gram_trace_sq_le \
  GeneralSoundnessKernel.sum_sqDist GeneralSoundnessKernel.sum_sqDist_sq GeneralSoundnessKernel.rank_d_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3 GeneralSoundnessKernel.shor_lift_psd \
  GeneralSoundnessKernel.lp_sdp_dual_certificate_sound GeneralSoundnessKernel.farkas_infeasibility_sound GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual \
  GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual GeneralSoundnessKernel.unordered_pairs_card GeneralSoundnessKernel.energy_ge_weak_edge_count \
  GeneralSoundnessKernel.weak_edge_count_le GeneralSoundnessKernel.retained_pairs_card GeneralSoundnessKernel.incident_pairs_card \
  GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness \
  GeneralRigidityUniqueness.projector_frobenius_contraction GeneralRigidityUniqueness.gram_from_squared_distances GeneralRigidityUniqueness.gram_frob_le_half_dist_sq \
  GeneralRigidityUniqueness.gram_diff_eq_sym_product GeneralRigidityUniqueness.sym_product_frobenius_lower GeneralRigidityUniqueness.procrustes_configuration_gram_lower \
  GeneralRigidityUniqueness.procrustes_cross_gram_square_lower GeneralRigidityUniqueness.procrustes_cross_gram_lower GeneralRigidityUniqueness.procrustes_midpoint_gram_lower \
  GeneralRigidityUniqueness.procrustes_displacement_bound GeneralRigidityUniqueness.orthogonal_group_isCompact GeneralRigidityUniqueness.exists_orthogonal_procrustes \
  GeneralRigidityUniqueness.procrustes_cross_posSemidef GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions GeneralRigidityUniqueness.procrustes_gram_bound \
  GeneralRigidityUniqueness.procrustes_displacement_le_gram_error GeneralRigidityUniqueness.centered_center GeneralRigidityUniqueness.gram_center \
  GeneralRigidityUniqueness.procrustes_glue_of_gram_bound GeneralRigidityUniqueness.congruent_collisionFree GeneralRigidityUniqueness.procrustes_glue_of_distance_bound \
  GeneralRigidityUniqueness.pairEnergy_symmetryInvariant GeneralRigidityUniqueness.taylor_second_order_integral_remainder GeneralRigidityUniqueness.taylor_second_order_integral_coercivity \
  GeneralRigidityUniqueness.gershgorin_lower_bound GeneralRigidityUniqueness.gershgorin_posDef GeneralRigidityUniqueness.sliced_hessian_integral_coercivity \
  GeneralRigidityUniqueness.sliced_hessian_strict_minimum GeneralRigidityUniqueness.isOpen_collisionFree GeneralRigidityUniqueness.congruent_globalMinimizer \
  GeneralRigidityUniqueness.global_minimizer_stationary GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness \
  LJ2DSeparationAndWitness.ljPair_ge_neg_one LJ2DSeparationAndWitness.ljPair_strictAntiOn LJ2DSeparationAndWitness.ljPair_strictMonoOn \
  LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches LJ2DSeparationAndWitness.ljPair_eliminates_short_weak \
  LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique LJ2DSeparationAndWitness.lj2d_3_equilateral_witness LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin \
  LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance LJ2DSeparationAndWitness.lj2d_stationary_virial_zero \
  LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition \
  MorseSeparationAndTransition.morsePair_ge_neg_one MorseSeparationAndTransition.morsePair_eq_neg_one_iff MorseSeparationAndTransition.morsePair_strictAntiOn \
  MorseSeparationAndTransition.morsePair_strictMonoOn MorseSeparationAndTransition.morseU_sq_hasDerivAt MorseSeparationAndTransition.morseU_sq_second_deriv \
  MorseSeparationAndTransition.morseU_sq_second_deriv_pos MorseSeparationAndTransition.morseU_sq_strictConvexOn MorseSeparationAndTransition.exp_taylor_lower_bound \
  MorseSeparationAndTransition.exp_taylor_upper_bound MorseSeparationAndTransition.morse4_global_min_and_unique MorseSeparationAndTransition.morse4_tetrahedron_attains \
  MorseSeparationAndTransition.morse_sublevel_star_budget_rmin MorseSeparationAndTransition.morse_stationary_virial_zero MorseSeparationAndTransition.morse_stationary_axial_force_balance \
  MorseSeparationAndTransition.morse8_witnesses_collisionFree MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound \
  MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d MorseSeparationAndTransition.exists_morse8_energy_crossover \
  MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs MorseSeparationAndTransition.morse8_structural_phase_transition
```

### SA-Conjecture-CatalysisHopf-ERK-v1


```yaml
record_id: SA-Conjecture-CatalysisHopf-ERK-v1
audit_kind: catalog_entry
entry_id: Conjecture-CatalysisHopf-ERK
module: Conjectures/CatalysisHopfERK
watched_files:
  - Conjectures/CatalysisHopfERK/ERK/CurveDifferentiation.lean
  - Conjectures/CatalysisHopfERK/ERK/Defs.lean
  - Conjectures/CatalysisHopfERK/ERK/Degree.lean
  - Conjectures/CatalysisHopfERK/ERK/Elimination.lean
  - Conjectures/CatalysisHopfERK/ERK/Frames.lean
  - Conjectures/CatalysisHopfERK/ERK/FullPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/FullStability.lean
  - Conjectures/CatalysisHopfERK/ERK/Gershgorin.lean
  - Conjectures/CatalysisHopfERK/ERK/IntervalMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/Jacobian.lean
  - Conjectures/CatalysisHopfERK/ERK/JacobianEntries.lean
  - Conjectures/CatalysisHopfERK/ERK/KineticMinor.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroStability.lean
  - Conjectures/CatalysisHopfERK/ERK/NegativeBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Nonphysical.lean
  - Conjectures/CatalysisHopfERK/ERK/ODE.lean
  - Conjectures/CatalysisHopfERK/ERK/PhysicalBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Quadratic.lean
  - Conjectures/CatalysisHopfERK/ERK/Reduction.lean
  - Conjectures/CatalysisHopfERK/ERK/RootIntervals.lean
  - Conjectures/CatalysisHopfERK/ERK/Sharpness.lean
  - Conjectures/CatalysisHopfERK/ERK/Slope.lean
  - Conjectures/CatalysisHopfERK/ERK/StabilitySign.lean
  - Conjectures/CatalysisHopfERK/ERK/StableCount.lean
  - Conjectures/CatalysisHopfERK/ERK/StableWitnesses.lean
  - Conjectures/CatalysisHopfERK/ERK/Statement.lean
  - Conjectures/CatalysisHopfERK/ERK/Stoichiometry.lean
  - Conjectures/CatalysisHopfERK/ERK/Tangents.lean
  - Conjectures/CatalysisHopfERK/ERK/UpperBound.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessFull.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessKonZero.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Certificates.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Counterexamples.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Crossing.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Defs.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Exclusions.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Hurwitz.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Minimality.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4MinimalRank2.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Simultaneous.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/NetLVReverseBimolecular.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/PlanarNetworks.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Spectral.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Statement.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/TwoSpeciesBoundary.lean
  - Conjectures/CatalysisHopfERK/Main.lean
  - Conjectures/CatalysisHopfERK/scripts/feliu_kaihnsa/Exclusions.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - Conjectures/CatalysisHopfERK/DERIVATION.md
  - Conjectures/CatalysisHopfERK/README.md
  - Conjectures/CatalysisHopfERK/paper/fig_kinase_curve.tex
  - Conjectures/CatalysisHopfERK/paper/fig_network.tex
  - Conjectures/CatalysisHopfERK/paper/main.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_left.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_right.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero_eigen.tex
  - Conjectures/CatalysisHopfERK/paper/tab_steady.tex
  - Conjectures/CatalysisHopfERK/paper/tab_summary.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 102
audited_declarations:
  - CatalysisHopfERK.ERK.erkFull_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10
  - CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
  - CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
  - CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed
  - CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero
  - CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

- **`checks.symbol`**: All 102 registered FQNs resolve uniquely across 3 modules (`ERK.Statement`: 8 theorem declarations; `FeliuKaihnsa.Certificates`: 70 aliases; `FeliuKaihnsa.Statement`: 24 aliases, all 94 aliases resolving to proved internal theorems across `FeliuKaihnsa/*`), with zero `sorry`/`admit`/`axiom`/`native_decide`. ERK theorems establish sharp upper bounds and attained rational witnesses `(5, 3)` for the full 12-species, 18-channel network (refuting Conjecture 5.10) and `(3, 2)` with exact class characterization for the `k_on = 0` 17-channel subnetwork. Feliu–Kaihnsa theorems verify three reverse-step deletion counterexample families (`net5`, `net4`, `netLV`) with explicit Jacobians, characteristic polynomials, crossing speeds (`5/202`, `-355/294`), first Lyapunov coefficients (`-6985/34138`, `-448865/132006`), rank-2 minimality, and two-species containment.
- **`checks.premises`**: ERK upper bounds quantify over all strictly positive rate vectors (`18` full / `17` for `k_on = 0`) and positive compatibility classes `IsPos x_0`; `IsHurwitzStable` checks negative real parts on the 9D stoichiometric subspace via kernel-evaluated rational interval matrices (`decide`, not `native_decide`). Witnesses construct states via sign-changing polynomial brackets at totals `(107/25, 37/10, 1)` and `(5, 7/5, 1)`. Deletion counterexamples explicitly verify `IsIsolatedIntermediateMotif`, channel relations, positive rates, and positive equilibria (`four_channels_needed` additionally requires stoichiometric rank `≥ 2`).
- **`checks.strength`** (`needs_revision`): **`needs_revision` (documentary/reproducibility wording; 0 broken Lean proofs)**: Every registered ERK sharp bound and Feliu–Kaihnsa counterexample theorem is sound and faithful, but documentary precision defects require correction before `v2` re-audit: (1) **Root-count misstatement (`DERIVATION.md:252`)**: describes the degree-7 eliminant `P_7` as having "*five positive roots*", whereas `P_7` has **six** positive real roots and one negative root (`paper/main.tex:767–786` lists the 6th positive root in `(3.69, 3.70)` as a non-physical ghost root, confirmed by `P_7(369/100) = 279036005467509/12500000 > 0` and `P_7(37/10) = -39308123159/625 < 0`), of which **five** are *physical* positive roots yielding positive equilibria; (2) **Broken/stale reproducibility command & toolchain (`paper/main.tex:1136` and version lines)**: the printed `verify_axioms.sh` command omits `--profile standard_only` and drops the `Conjectures.` module prefix (`CatalysisHopfERK.ERK.Statement`), and `paper/main.tex` cites stale `Lean 4.34.1` (`v4.36.0` pinned).
- **`boundaries`**: **Actionable revision items**: (i) change `DERIVATION.md:252` from "five positive roots" to "five physical positive roots" (noting the 6th non-physical positive root in `(3.69, 3.70)`); (ii) update the `verify_axioms.sh` command at `paper/main.tex:1136` to include `--profile standard_only` and `Conjectures.CatalysisHopfERK.ERK.Statement`, and update `Lean 4.34.1` strings to `v4.36.0`; (iii) clarify the sub-suite mapping where `PAPERS.md:36` counts all 102 declarations while `paper/main.tex` covers the 8 ERK theorems (94 Feliu–Kaihnsa declarations are documented in `DERIVATION.md`/`README.md`). Additional caveats: `HasSimpleHopfCrossing` certifies local spectral transversality (limit-cycle existence/supercriticality relies on classical Hopf theorem); `netLV` certifies a pure-imaginary pair only (not transversal crossing); Routh-table saddle counts in `main.tex` lie outside the 8 registered ERK theorems.
- **`evidence`**: Primary references: Companion paper `Conjectures/CatalysisHopfERK/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106429`; `DERIVATION.md`; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria \
  CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10 CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Certificates \
  CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement \
  CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

### SA-Conjecture-PhaseEq-NRTL-Wilson-v1


```yaml
record_id: SA-Conjecture-PhaseEq-NRTL-Wilson-v1
audit_kind: catalog_entry
entry_id: Conjecture-PhaseEq-NRTL-Wilson
module: Conjectures/PhaseEqThermo
watched_files:
  - Conjectures/PhaseEqThermo/Defs.lean
  - Conjectures/PhaseEqThermo/Main.lean
  - Conjectures/PhaseEqThermo/NRTL.lean
  - Conjectures/PhaseEqThermo/RegularSolution.lean
  - Conjectures/PhaseEqThermo/TsubokaKatayama.lean
  - Conjectures/PhaseEqThermo/Wilson.lean
  - Conjectures/PhaseEqThermo/DERIVATION.md
  - Conjectures/PhaseEqThermo/README.md
  - Conjectures/PhaseEqThermo/certificates/nrtl_llle_cert.json
  - Conjectures/PhaseEqThermo/certificates/regular_llle_analysis.json
  - Conjectures/PhaseEqThermo/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 106
audited_declarations:
  - PhaseEqThermo.convex_posOrthant
  - PhaseEqThermo.convex_openSimplex
  - PhaseEqThermo.tpdFromGrad_eq_tpdFromChemPot
  - PhaseEqThermo.StrictConvexOn_no_phase_split
  - PhaseEqThermo.wilsonDenom_pos
  - PhaseEqThermo.wilsonGmix_eq_ideal_add_excess
  - PhaseEqThermo.perspective_log_convex
  - PhaseEqThermo.perspective_log_eq_iff
  - PhaseEqThermo.coordFunctional_apply
  - PhaseEqThermo.wilsonGmix_convexOn_posOrthant_of_nonneg
  - PhaseEqThermo.wilsonGmix_convexOn_openSimplex_of_nonneg
  - PhaseEqThermo.wilsonGmix_convexOn_posOrthant
  - PhaseEqThermo.wilsonGmix_convexOn_openSimplex
  - PhaseEqThermo.wilsonGmix_eq_iff_ratios
  - PhaseEqThermo.wilsonGmix_eq_iff_ray
  - PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex
  - PhaseEqThermo.wilsonGmix_strictConvexOn_standard
  - PhaseEqThermo.wilsonGmix_identity
  - PhaseEqThermo.wilson_no_phase_split
  - PhaseEqThermo.wilson_euler
  - PhaseEqThermo.wilson_hasFDerivAt
  - PhaseEqThermo.wilson_tpd_closed
  - PhaseEqThermo.wilson_tpd_nonneg
  - PhaseEqThermo.wilson_tpd_zero_iff
  - PhaseEqThermo.wilson_no_negative_tpd
  - PhaseEqThermo.wilson_chemPot_injective
  - PhaseEqThermo.wilson_no_common_tangent
  - PhaseEqThermo.tkWilsonGmix_simplex
  - PhaseEqThermo.tkWilsonGmix_eq_ideal_add_excess
  - PhaseEqThermo.tkWilsonGmix_homogeneous
  - PhaseEqThermo.tkWilsonGmix_equal_volumes
  - PhaseEqThermo.tkWilsonGmix_strictConvexOn_equal_volumes
  - PhaseEqThermo.tkWilson_no_phase_split_equal_volumes
  - PhaseEqThermo.tkWilsonChemPot_equal_volumes
  - PhaseEqThermo.tkWilson_no_common_tangent_equal_volumes
  - PhaseEqThermo.tkWilson_euler
  - PhaseEqThermo.tkWilson_hasFDerivAt
  - PhaseEqThermo.tkWilson_binary_midpoint_violation
  - PhaseEqThermo.tkWilson_binary_not_convex
  - PhaseEqThermo.tkWilson_binary_negative_tpd
  - PhaseEqThermo.tkWilson_binary_common_tangent
  - PhaseEqThermo.regSolGmix_simplex
  - PhaseEqThermo.regSolGmix_homogeneous
  - PhaseEqThermo.regSol_euler
  - PhaseEqThermo.regSol_hasFDerivAt
  - PhaseEqThermo.regHessDet_spinodal
  - PhaseEqThermo.regSol_directional_second
  - PhaseEqThermo.regSecondDeriv_reduced
  - PhaseEqThermo.regHess_posDef_iff
  - PhaseEqThermo.regGlobal_posDef_iff
  - PhaseEqThermo.regQuadFace_discriminant_iff
  - PhaseEqThermo.regGlobal_posDef_discriminant_iff
  - PhaseEqThermo.regConvex_curvature_nonneg
  - PhaseEqThermo.regStrictConvex_of_faces_nonneg
  - PhaseEqThermo.regNoPhaseSplit_of_faces_nonneg
  - PhaseEqThermo.regNoCommonTangent_of_faces_nonneg
  - PhaseEqThermo.regIsland_spinodal
  - PhaseEqThermo.regIsland_not_convex
  - PhaseEqThermo.regSym_strictConvex
  - PhaseEqThermo.regCenter_spinodal
  - PhaseEqThermo.regCenter_curvature
  - PhaseEqThermo.regCenter_posDef_iff
  - PhaseEqThermo.regFourPhase_contacts
  - PhaseEqThermo.regFourPhase_global
  - PhaseEqThermo.regFourPhase_minimum_value
  - PhaseEqThermo.regFourPhase_support
  - PhaseEqThermo.regFourPhase_LLLE
  - PhaseEqThermo.regIso_restriction
  - PhaseEqThermo.regIso_tcp_iff
  - PhaseEqThermo.regIso_tcp_axis_curvature
  - PhaseEqThermo.regIso_tcp_symmetric_iff
  - PhaseEqThermo.regEntropy_lower
  - PhaseEqThermo.regCentralRegion_positive
  - PhaseEqThermo.regThreePhase_of_large_pairs
  - PhaseEqThermo.regTilted_support_below_center
  - PhaseEqThermo.regIsland_binary_edges
  - PhaseEqThermo.regStrip_no_LLLE
  - PhaseEqThermo.regStrip_no_LLLE_cyclic
  - PhaseEqThermo.regIso_relaxed_path_derivatives
  - PhaseEqThermo.regIso_effective_quartic
  - PhaseEqThermo.regTilted_parameter_interval
  - PhaseEqThermo.nrtlGmix_simplex
  - PhaseEqThermo.nrtlGmix_homogeneous
  - PhaseEqThermo.nrtl_euler
  - PhaseEqThermo.nrtl_hasFDerivAt
  - PhaseEqThermo.nrtl_ideal_curvature_lower
  - PhaseEqThermo.nrtl_line_hasDerivAt
  - PhaseEqThermo.nrtl_ideal_curvature_sharp
  - PhaseEqThermo.nrtl_line_hasDerivAt_deriv
  - PhaseEqThermo.nrtl_second_deriv
  - PhaseEqThermo.nrtl_excess_curvature_bound
  - PhaseEqThermo.nrtl_curvature_pos_of_bound
  - PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound
  - PhaseEqThermo.nrtl_no_phase_split_of_bound
  - PhaseEqThermo.nrtl_no_common_tangent_of_bound
  - PhaseEqThermo.nrtl_symmetric_matrix
  - PhaseEqThermo.nrtl_symmetric_curvature_parameters
  - PhaseEqThermo.nrtl_ternary_three_quarters_bound
  - PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex
  - PhaseEqThermo.nrtl_ternary_three_quarters_no_phase_split
  - PhaseEqThermo.nrtl_ternary_three_quarters_no_common_tangent
  - PhaseEqThermo.nrtl_LLLE_matrix
  - PhaseEqThermo.nrtl_LLLE_simplex_formula
  - PhaseEqThermo.nrtl_symmetric_strict_LLLE
  - PhaseEqThermo.nrtl_LLLE_negative_tpd
  - PhaseEqThermo.nrtl_LLLE_not_convex
```

- **`checks.symbol`**: All 106 registered FQNs resolve uniquely to public theorems across 5 modules (`Defs` 4, `Wilson` 23, `TsubokaKatayama` 14, `RegularSolution` 40, `NRTL` 25), with zero `sorry`/`admit`/`axiom`/`native_decide`. Definitions (`OpenSimplex`, `IsPhaseSplit`, `IsCommonTangentEquilibrium`, `wilsonGmix`, `tkWilsonGmix`, `regSolGmix`, `nrtlGmix`, `NRTLConvexityBound`) reproduce the standard activity-coefficient models verbatim. Theorems prove Wilson global strict convexity and no-phase-split/no-common-tangent on `OpenSimplex n` for entrywise `Λ > 0`, Tsuboka–Katayama equal-volume collapse and binary non-convexity/negative-TPD/common-tangent witness (`t = 1/4`), regular-solution Hessian/face criteria, Meijering spinodal island (`(-4, 19/10, 19/10)` at `(1/4, 1/4, 1/2)`), `ω ≤ 2` strict convexity, `ω = 4 ln 2` four-phase contact, LLLE existence and strip exclusions, NRTL exact 2nd derivative and `L¹` curvature bound (`2(1 + d)b < 1 ⇒` strict convexity / no phase split / no common tangent), symmetric ternary instantiation (`α = 1/5, t = 3/4`), and analytic `nrtl_symmetric_strict_LLLE` (`α = 1/5, t = 5 ln 2`).
- **`checks.premises`**: Wilson strict convexity requires entrywise `0 < Λ i j` on `OpenSimplex n` (nonnegative with positive row sums gives non-strict convexity; positive rays can tie on the orthant). NRTL convexity takes `0 < G i j`, `NRTLConvexityBound τ G d b` (`0 ≤ d, b` and the two per-entry column inequalities), and strict `2(1 + d)b < 1` (sufficiency only: at equality `2(1 + d)b = 1`, e.g., symmetric binary `α = 0, t = 1`, the energy remains strictly convex with zero midpoint curvature). Explicit ternary witnesses establish nonemptiness of both strictly convex and strict-LLLE parameter regimes.
- **`checks.strength`** (caveat): **Caveat**: All 106 Lean theorems are faithful and properly qualified (open simplex, strict inequality, sufficient-only); caveats concern the manuscript-to-kernel boundary and stale manuscript metadata: (i) the `O(n²)` closed-form column-spread reduction to `NRTLConvexityBound` for general asymmetric matrices is a paper-level proof (only the symmetric cross-section is instantiated in Lean); (ii) the `α → 0` binary tightness remark (`prop:alpha0`) is analytic and unformalized (disclosed in `README.md`, though presented in the abstract without marking it unformalized); (iii) `paper/main.tex` (`lines 55, 82, 1552–1578`) carries stale `Lean 4.34.1` strings, states the suite is outside the main build, and cites a non-existent `scripts/verify_all.sh` (at `620b4b4b` it builds in `Conjectures.+` under `v4.36.0` and is audited by `scripts/verify_axioms.sh` / `scripts/check_repo.py`).
- **`boundaries`**: Sufficient-only convexity criteria on `OpenSimplex n` (failing `2(1 + d)b < 1` does not certify phase split; algorithmic fallback is paper-level). Two JSON files under `certificates/` (`nrtl_llle_cert.json`, `regular_llle_analysis.json`) are un-formalized numerical artifacts whose generator (`nrtl_llle_certify.py`) is not in the repository (disclosed in `README.md`, not consumed by Lean). `nrtl_symmetric_strict_LLLE` proves existence of a strict three-liquid equilibrium analytically without asserting uniqueness or coordinate boxes.
- **`evidence`**: Primary references: Companion paper `Conjectures/PhaseEqThermo/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106434`; `DERIVATION.md`; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.Defs PhaseEqThermo.convex_posOrthant PhaseEqThermo.convex_openSimplex PhaseEqThermo.tpdFromGrad_eq_tpdFromChemPot PhaseEqThermo.StrictConvexOn_no_phase_split
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.Wilson \
  PhaseEqThermo.wilsonDenom_pos PhaseEqThermo.wilsonGmix_eq_ideal_add_excess PhaseEqThermo.perspective_log_convex \
  PhaseEqThermo.perspective_log_eq_iff PhaseEqThermo.coordFunctional_apply PhaseEqThermo.wilsonGmix_convexOn_posOrthant_of_nonneg \
  PhaseEqThermo.wilsonGmix_convexOn_openSimplex_of_nonneg PhaseEqThermo.wilsonGmix_convexOn_posOrthant PhaseEqThermo.wilsonGmix_convexOn_openSimplex \
  PhaseEqThermo.wilsonGmix_eq_iff_ratios PhaseEqThermo.wilsonGmix_eq_iff_ray PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex \
  PhaseEqThermo.wilsonGmix_strictConvexOn_standard PhaseEqThermo.wilsonGmix_identity PhaseEqThermo.wilson_no_phase_split \
  PhaseEqThermo.wilson_euler PhaseEqThermo.wilson_hasFDerivAt PhaseEqThermo.wilson_tpd_closed \
  PhaseEqThermo.wilson_tpd_nonneg PhaseEqThermo.wilson_tpd_zero_iff PhaseEqThermo.wilson_no_negative_tpd \
  PhaseEqThermo.wilson_chemPot_injective PhaseEqThermo.wilson_no_common_tangent
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.TsubokaKatayama \
  PhaseEqThermo.tkWilsonGmix_simplex PhaseEqThermo.tkWilsonGmix_eq_ideal_add_excess PhaseEqThermo.tkWilsonGmix_homogeneous \
  PhaseEqThermo.tkWilsonGmix_equal_volumes PhaseEqThermo.tkWilsonGmix_strictConvexOn_equal_volumes PhaseEqThermo.tkWilson_no_phase_split_equal_volumes \
  PhaseEqThermo.tkWilsonChemPot_equal_volumes PhaseEqThermo.tkWilson_no_common_tangent_equal_volumes PhaseEqThermo.tkWilson_euler \
  PhaseEqThermo.tkWilson_hasFDerivAt PhaseEqThermo.tkWilson_binary_midpoint_violation PhaseEqThermo.tkWilson_binary_not_convex \
  PhaseEqThermo.tkWilson_binary_negative_tpd PhaseEqThermo.tkWilson_binary_common_tangent
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.RegularSolution \
  PhaseEqThermo.regSolGmix_simplex PhaseEqThermo.regSolGmix_homogeneous PhaseEqThermo.regSol_euler \
  PhaseEqThermo.regSol_hasFDerivAt PhaseEqThermo.regHessDet_spinodal PhaseEqThermo.regSol_directional_second \
  PhaseEqThermo.regSecondDeriv_reduced PhaseEqThermo.regHess_posDef_iff PhaseEqThermo.regGlobal_posDef_iff \
  PhaseEqThermo.regQuadFace_discriminant_iff PhaseEqThermo.regGlobal_posDef_discriminant_iff PhaseEqThermo.regConvex_curvature_nonneg \
  PhaseEqThermo.regStrictConvex_of_faces_nonneg PhaseEqThermo.regNoPhaseSplit_of_faces_nonneg PhaseEqThermo.regNoCommonTangent_of_faces_nonneg \
  PhaseEqThermo.regIsland_spinodal PhaseEqThermo.regIsland_not_convex PhaseEqThermo.regSym_strictConvex \
  PhaseEqThermo.regCenter_spinodal PhaseEqThermo.regCenter_curvature PhaseEqThermo.regCenter_posDef_iff \
  PhaseEqThermo.regFourPhase_contacts PhaseEqThermo.regFourPhase_global PhaseEqThermo.regFourPhase_minimum_value \
  PhaseEqThermo.regFourPhase_support PhaseEqThermo.regFourPhase_LLLE PhaseEqThermo.regIso_restriction \
  PhaseEqThermo.regIso_tcp_iff PhaseEqThermo.regIso_tcp_axis_curvature PhaseEqThermo.regIso_tcp_symmetric_iff \
  PhaseEqThermo.regEntropy_lower PhaseEqThermo.regCentralRegion_positive PhaseEqThermo.regThreePhase_of_large_pairs \
  PhaseEqThermo.regTilted_support_below_center PhaseEqThermo.regIsland_binary_edges PhaseEqThermo.regStrip_no_LLLE \
  PhaseEqThermo.regStrip_no_LLLE_cyclic PhaseEqThermo.regIso_relaxed_path_derivatives PhaseEqThermo.regIso_effective_quartic \
  PhaseEqThermo.regTilted_parameter_interval
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.NRTL \
  PhaseEqThermo.nrtlGmix_simplex PhaseEqThermo.nrtlGmix_homogeneous PhaseEqThermo.nrtl_euler \
  PhaseEqThermo.nrtl_hasFDerivAt PhaseEqThermo.nrtl_ideal_curvature_lower PhaseEqThermo.nrtl_line_hasDerivAt \
  PhaseEqThermo.nrtl_ideal_curvature_sharp PhaseEqThermo.nrtl_line_hasDerivAt_deriv PhaseEqThermo.nrtl_second_deriv \
  PhaseEqThermo.nrtl_excess_curvature_bound PhaseEqThermo.nrtl_curvature_pos_of_bound PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound \
  PhaseEqThermo.nrtl_no_phase_split_of_bound PhaseEqThermo.nrtl_no_common_tangent_of_bound PhaseEqThermo.nrtl_symmetric_matrix \
  PhaseEqThermo.nrtl_symmetric_curvature_parameters PhaseEqThermo.nrtl_ternary_three_quarters_bound PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex \
  PhaseEqThermo.nrtl_ternary_three_quarters_no_phase_split PhaseEqThermo.nrtl_ternary_three_quarters_no_common_tangent PhaseEqThermo.nrtl_LLLE_matrix \
  PhaseEqThermo.nrtl_LLLE_simplex_formula PhaseEqThermo.nrtl_symmetric_strict_LLLE PhaseEqThermo.nrtl_LLLE_negative_tpd \
  PhaseEqThermo.nrtl_LLLE_not_convex
```

### SA-Conjecture-FancherHorowitz-TUR-v1


```yaml
record_id: SA-Conjecture-FancherHorowitz-TUR-v1
audit_kind: catalog_entry
entry_id: Conjecture-FancherHorowitz-TUR
module: Conjectures/FancherHorowitz
watched_files:
  - Conjectures/FancherHorowitz/AdjointDualityC.lean
  - Conjectures/FancherHorowitz/BidirectedCycles.lean
  - Conjectures/FancherHorowitz/BinaryCutConjectureC.lean
  - Conjectures/FancherHorowitz/BipartiteCutC.lean
  - Conjectures/FancherHorowitz/CactusClosure.lean
  - Conjectures/FancherHorowitz/Defs.lean
  - Conjectures/FancherHorowitz/DetailedBalance.lean
  - Conjectures/FancherHorowitz/GeneralTheorems.lean
  - Conjectures/FancherHorowitz/GeneralizedTheta.lean
  - Conjectures/FancherHorowitz/Main.lean
  - Conjectures/FancherHorowitz/MultigraphLifting.lean
  - Conjectures/FancherHorowitz/N3Complete.lean
  - Conjectures/FancherHorowitz/N4Complete.lean
  - Conjectures/FancherHorowitz/OneSidedBinaryCutC.lean
  - Conjectures/FancherHorowitz/Q3Erratum.lean
  - Conjectures/FancherHorowitz/Q3ErratumLimit.lean
  - Conjectures/FancherHorowitz/RefutationAB.lean
  - Conjectures/FancherHorowitz/RefutationAB_N5.lean
  - Conjectures/FancherHorowitz/RefutationCompleteGraphs.lean
  - Conjectures/FancherHorowitz/SingleBranching.lean
  - Conjectures/FancherHorowitz/StrictSeparationN5.lean
  - Conjectures/FancherHorowitz/SubgraphClosure.lean
  - Conjectures/FancherHorowitz/ThetaK23Complete.lean
  - Conjectures/FancherHorowitz/TreewidthTwoComplete.lean
  - Conjectures/FancherHorowitz/DERIVATION.md
  - Conjectures/FancherHorowitz/README.md
  - Conjectures/FancherHorowitz/paper/figures/fig_binary_cut_k22.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_gn5_counterexample.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_hierarchy.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_q3_erratum.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_tw2_induction.tex
  - Conjectures/FancherHorowitz/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 63
audited_declarations:
  - FancherHorowitz.adjObs_surjective_zeroSum
  - FancherHorowitz.balLaplacian_strictly_accretive
  - FancherHorowitz.conjectureC_iff_forall_adjObs_bound
  - FancherHorowitz.conjectureC_iff_forall_eq8
  - FancherHorowitz.globalW_potential_implies_adjObs_bound
  - FancherHorowitz.oneSidedBinaryCut_eq8_all_N
  - FancherHorowitz.conjectureA_bidirCycle
  - FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
  - FancherHorowitz.adjoint_edge_identity_all_N
  - FancherHorowitz.adjoint_trilinear_identity_all_N
  - FancherHorowitz.binaryCut_conjectureC_all_N
  - FancherHorowitz.kirchhoff_stationary_all_N
  - FancherHorowitz.bidirected_allCuts_N_le_five
  - FancherHorowitz.bidirected_twoComponent_binaryCut_all_N
  - FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.bipartite_minSideTwo_eq8_all_N
  - FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N
  - FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.conjectureADom_bidirCycle
  - FancherHorowitz.conjectureADom_wedge
  - FancherHorowitz.conjectures_cactus_spanning_subgraph
  - FancherHorowitz.conjectureADom_detailedBalance
  - FancherHorowitz.conjectureA_iff_conjectureB
  - FancherHorowitz.conjectureADom_generalizedTheta
  - FancherHorowitz.conjectures_K2k
  - FancherHorowitz.multiConjectures_K2k_all_multigraphs
  - FancherHorowitz.multiConjectureA_iff_multiConjectureB
  - FancherHorowitz.multiConjectures_at_most_four_states
  - FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
  - FancherHorowitz.conjectureADom_K4
  - FancherHorowitz.conjectures_four_state_of_strongly_connected
  - FancherHorowitz.sharp_dimension_threshold_AB
  - FancherHorowitz.multi_adjoint_trilinear_gap_all_N
  - FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.not_gcs_K22_all_families
  - FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.singletonCut_conjectureC_all_N
  - FancherHorowitz.q3_erratum_refutation
  - FancherHorowitz.q3_finite_rate_refutes_three_quarters
  - FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
  - FancherHorowitz.L_n5_separation_gap
  - FancherHorowitz.not_conjectureA_G_n5
  - FancherHorowitz.not_conjectureB_G_n5
  - FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
  - FancherHorowitz.conjectureADom_singleBranching
  - FancherHorowitz.multiConjectures_bicyclic
  - FancherHorowitz.multiConjectures_singleBranching_all_multigraphs
  - FancherHorowitz.pl_first_hit_prob
  - FancherHorowitz.conjectureC_G_n5
  - FancherHorowitz.conjectureC_prime_G_n5
  - FancherHorowitz.strict_separation_AB_vs_C
  - FancherHorowitz.conjectureA_of_spanning_supergraph
  - FancherHorowitz.conjectureADom_K23
  - FancherHorowitz.conjectureADom_Theta123
  - FancherHorowitz.G_n5_hasK4Minor
  - FancherHorowitz.P_mat_balFlux
  - FancherHorowitz.balancedFlux_conjectureADom_noK4Minor
  - FancherHorowitz.conjectureADom_noK4Minor
  - FancherHorowitz.multiConjectures_noK4Minor
  - FancherHorowitz.noK4Minor_exists_deg_le_two
  - FancherHorowitz.noK4Minor_of_contract
  - FancherHorowitz.noK4Minor_of_subgraph
  - FancherHorowitz.sharp_minor_threshold_AB
```

- **`checks.symbol`**: All 63 registered FQNs resolve uniquely to public theorems across 20 modules, with zero `sorry`/`admit`/`axiom`/`native_decide`. Formalized predicates (`ConjectureA/B/C`, `MultiConjectureA/B`, `TreeFamily`, `IsUniquelyConstructable`, `treeSum`, `steadyState`, `P_mat`, `G_factor`, `logResponse`, `covariance`) encode finite spanning-tree sums over loopless directed (multi)graphs. Headline theorems prove `conjectureA_iff_conjectureB`, `sharp_dimension_threshold_AB` (`N ≤ 4` universal vs `K_N` counterexample for `N ≥ 5`, with minimal 5-state 8-arc witness `G_n5` having gap `13/7125`), `sharp_minor_threshold_AB` (`K_4`-minor-free vs `G_n5`), `strict_separation_AB_vs_C`, `conjectureC_iff_forall_eq8` via adjoint trilinear collapse and balanced-Laplacian accretivity, the all-`N` binary-cut Conjecture C hierarchy, and the `Q_3` erratum (`q3_erratum_refutation`, `q3_finite_rate_refutes_three_quarters`, `q3_finite_rate_sensitivity_approx_quarter`).
- **`checks.premises`**: Threshold theorems assume finite loopless strongly connected digraphs/multigraphs with strictly positive edge rates (`W > 0`); `A`/`B` select convex weights independent of perturbation `d`, whereas `C` allows weights to depend on fixed `(W, d)`. Concrete positive-rate witnesses (`G_n5`, `K_4`, `K_{2,k}`, bidirected cycles, detailed-balance graphs, and the `Q_3` Gray-code Hamilton cycle) establish non-vacuity. On `Q_3`, strictly positive finite rates force strictly positive steady-state probabilities at all 8 states, so `π_two` (supported on `{000, 111}`) is realized only in the limit.
- **`checks.strength`** (`needs_revision`): **`needs_revision` (documentary/abstract wording; 0 broken Lean proofs)**: All 63 Lean theorems are faithful and verify the sharp thresholds, strict `A ⇔ B ⊊ C' ⇒ C` separation, and `Q_3` refutation of `3/4`, but documentary overstatements require correction before `v2` re-audit: (1) **Exact-attainment misstatement (`DERIVATION.md:17`)**: states "*the value [1/4] is reached by strictly positive finite rates*", whereas `q3_finite_rate_sensitivity_approx_quarter` (`Q3ErratumLimit.lean:309`) proves `∀ δ > 0, ∀ ε_0 > 0, ∃ W > 0` with `|obsResponse - 1/4| < δ` and `|steadyState - π_two| < ε_0` (arbitrarily close approximation; exact attainment at finite positive rates is not established by this theorem, while exact `1/4` is proved for the limit distribution `π_two` in `cov_Q_bound_alphaGray_eq_quarter`); (2) **Abstract trust-boundary & minimality overstatements (`paper/main.tex:143`)**: (i) reports the exhaustive `N ≤ 5` SI Theorem 1 (`U(G) = D(G)`) census (`21,589/21,589` families) without marking that it is an external computation whose replay script is absent from the repository (as `README.md` discloses), and (ii) calls `1/4` "*the true uniquely constructable minimum sensitivity*" without separating the Lean upper-bound witness (`≤ 1/4` and `< 3/4`, as `README.md` states) from the external enumeration lower bound (`main.tex:671–676`); (3) **Missing registration-scope qualifier & stale filename/toolchain (`paper/main.tex:728, 737`)**: cites `224` public theorems across the 24 Lean files (matching `README.md:75`) without noting that `63` of them are registered in `formalization.yaml`, and cites stale `FancherHorowitz.lean` and `Lean v4.34.1` (at `620b4b4b`: `Conjectures/FancherHorowitz/Main.lean`, `v4.36.0`).
- **`boundaries`**: **Actionable revision items**: (i) change `DERIVATION.md:17` from "is reached by" to "is approximated arbitrarily closely by strictly positive finite rates"; (ii) add trust-boundary qualifiers to `paper/main.tex:143` for the external `N ≤ 5` census and the external lower-bound side of `1/4`; (iii) in `paper/main.tex:728, 737`, keep both counts with explicit scopes (`224` public Lean theorems across the 24 files / `63` registered in `formalization.yaml`) and sync `FancherHorowitz.lean` → `Conjectures/FancherHorowitz/Main.lean` and `Lean v4.34.1` → `v4.36.0`. Additional caveats: `N ≤ 3` Conjecture C (`N3Complete.lean`) is proved in tree but unregistered; Lean formalizes finite spanning-tree sums (identification with physical `∂_λ ln π_r` is a modeling step, and no entropy-production/variance TUR is formalized); general Conjecture C for `N ≥ 5` and SI Theorem 1 for `N ≥ 6` remain open.
- **`evidence`**: Primary references: Companion paper `Conjectures/FancherHorowitz/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106436`; `DERIVATION.md`; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.AdjointDualityC \
  FancherHorowitz.adjObs_surjective_zeroSum FancherHorowitz.balLaplacian_strictly_accretive FancherHorowitz.conjectureC_iff_forall_adjObs_bound \
  FancherHorowitz.conjectureC_iff_forall_eq8 FancherHorowitz.globalW_potential_implies_adjObs_bound FancherHorowitz.oneSidedBinaryCut_eq8_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BidirectedCycles FancherHorowitz.conjectureA_bidirCycle FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BinaryCutConjectureC FancherHorowitz.adjoint_edge_identity_all_N FancherHorowitz.adjoint_trilinear_identity_all_N FancherHorowitz.binaryCut_conjectureC_all_N FancherHorowitz.kirchhoff_stationary_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BipartiteCutC \
  FancherHorowitz.bidirected_allCuts_N_le_five FancherHorowitz.bidirected_twoComponent_binaryCut_all_N FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N \
  FancherHorowitz.bipartite_minSideTwo_eq8_all_N FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.CactusClosure FancherHorowitz.conjectureADom_bidirCycle FancherHorowitz.conjectureADom_wedge FancherHorowitz.conjectures_cactus_spanning_subgraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.DetailedBalance FancherHorowitz.conjectureADom_detailedBalance
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralTheorems FancherHorowitz.conjectureA_iff_conjectureB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralizedTheta FancherHorowitz.conjectureADom_generalizedTheta FancherHorowitz.conjectures_K2k FancherHorowitz.multiConjectures_K2k_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.MultigraphLifting FancherHorowitz.multiConjectureA_iff_multiConjectureB FancherHorowitz.multiConjectures_at_most_four_states FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.N4Complete FancherHorowitz.conjectureADom_K4 FancherHorowitz.conjectures_four_state_of_strongly_connected FancherHorowitz.sharp_dimension_threshold_AB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.OneSidedBinaryCutC \
  FancherHorowitz.multi_adjoint_trilinear_gap_all_N FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.not_gcs_K22_all_families \
  FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.singletonCut_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3Erratum FancherHorowitz.q3_erratum_refutation
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3ErratumLimit FancherHorowitz.q3_finite_rate_refutes_three_quarters FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationAB_N5 FancherHorowitz.L_n5_separation_gap FancherHorowitz.not_conjectureA_G_n5 FancherHorowitz.not_conjectureB_G_n5
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationCompleteGraphs FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SingleBranching FancherHorowitz.conjectureADom_singleBranching FancherHorowitz.multiConjectures_bicyclic FancherHorowitz.multiConjectures_singleBranching_all_multigraphs FancherHorowitz.pl_first_hit_prob
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.StrictSeparationN5 FancherHorowitz.conjectureC_G_n5 FancherHorowitz.conjectureC_prime_G_n5 FancherHorowitz.strict_separation_AB_vs_C
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SubgraphClosure FancherHorowitz.conjectureA_of_spanning_supergraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.ThetaK23Complete FancherHorowitz.conjectureADom_K23 FancherHorowitz.conjectureADom_Theta123
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.TreewidthTwoComplete \
  FancherHorowitz.G_n5_hasK4Minor FancherHorowitz.P_mat_balFlux FancherHorowitz.balancedFlux_conjectureADom_noK4Minor \
  FancherHorowitz.conjectureADom_noK4Minor FancherHorowitz.multiConjectures_noK4Minor FancherHorowitz.noK4Minor_exists_deg_le_two \
  FancherHorowitz.noK4Minor_of_contract FancherHorowitz.noK4Minor_of_subgraph FancherHorowitz.sharp_minor_threshold_AB
```

### SA-Conjecture-Mohar-MedianEigenvalues-v1


```yaml
record_id: SA-Conjecture-Mohar-MedianEigenvalues-v1
audit_kind: catalog_entry
entry_id: Conjecture-Mohar-MedianEigenvalues
module: Conjectures/Mohar
watched_files:
  - Conjectures/Mohar/D4/CertificateBounds.lean
  - Conjectures/Mohar/D4/GraphMoments.lean
  - Conjectures/Mohar/D4/Integrality.lean
  - Conjectures/Mohar/D4/IntervalBounds.lean
  - Conjectures/Mohar/D4/Main.lean
  - Conjectures/Mohar/D4/Polynomials.lean
  - Conjectures/Mohar/Extensions/Conjecture62Extensions.lean
  - Conjectures/Mohar/Extensions/Conjecture62Girth.lean
  - Conjectures/Mohar/Extensions/Conjecture64Connected.lean
  - Conjectures/Mohar/Extensions/Conjecture64Disproof.lean
  - Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean
  - Conjectures/Mohar/General/GraphMoments.lean
  - Conjectures/Mohar/General/Integrality.lean
  - Conjectures/Mohar/General/LargeD.lean
  - Conjectures/Mohar/General/MoharAllD.lean
  - Conjectures/Mohar/General/MoharTheorem.lean
  - Conjectures/Mohar/General/Pilot6.lean
  - Conjectures/Mohar/General/Pilot7.lean
  - Conjectures/Mohar/General/ReflectiveArithmetic.lean
  - Conjectures/Mohar/General/ReflectiveChecker.lean
  - Conjectures/Mohar/General/ReflectivePolynomials.lean
  - Conjectures/Mohar/General/SmallDegrees/D11.lean
  - Conjectures/Mohar/General/SmallDegrees/D12.lean
  - Conjectures/Mohar/General/SmallDegrees/D13.lean
  - Conjectures/Mohar/General/SmallDegrees/D14.lean
  - Conjectures/Mohar/General/SmallDegrees/D15.lean
  - Conjectures/Mohar/General/SmallDegrees/D16.lean
  - Conjectures/Mohar/General/SmallDegrees/D18.lean
  - Conjectures/Mohar/General/SmallDegrees/D19.lean
  - Conjectures/Mohar/General/SmallDegrees/D20.lean
  - Conjectures/Mohar/General/SmallDegrees/D21.lean
  - Conjectures/Mohar/General/SmallDegrees/D22.lean
  - Conjectures/Mohar/General/SmallDegrees/D23.lean
  - Conjectures/Mohar/General/SmallDegrees/D24.lean
  - Conjectures/Mohar/General/SmallDegrees/D25.lean
  - Conjectures/Mohar/General/SmallDegrees/D27.lean
  - Conjectures/Mohar/General/SmallDegrees/D28.lean
  - Conjectures/Mohar/General/SmallDegrees/D29.lean
  - Conjectures/Mohar/General/SmallDegrees/D3.lean
  - Conjectures/Mohar/General/SmallDegrees/D30.lean
  - Conjectures/Mohar/General/SmallDegrees/D31.lean
  - Conjectures/Mohar/General/SmallDegrees/D32.lean
  - Conjectures/Mohar/General/SmallDegrees/D33.lean
  - Conjectures/Mohar/General/SmallDegrees/D34.lean
  - Conjectures/Mohar/General/SmallDegrees/D35.lean
  - Conjectures/Mohar/General/SmallDegrees/D36.lean
  - Conjectures/Mohar/General/SmallDegrees/D38.lean
  - Conjectures/Mohar/General/SmallDegrees/D39.lean
  - Conjectures/Mohar/General/SmallDegrees/D8.lean
  - Conjectures/Mohar/General/SmallDegrees/D9.lean
  - Conjectures/Mohar/General/SmallDegreesAll.lean
  - Conjectures/Mohar/General/UpperAndSquare.lean
  - Conjectures/Mohar/DERIVATION.md
  - Conjectures/Mohar/README.md
  - Conjectures/Mohar/README.zh-CN.md
  - Conjectures/Mohar/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 64
audited_declarations:
  - MoharD4.mohar_d4_neg_tail_lt_general
  - MoharD4.mohar_d4_neg_tail_lt
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
  - MoharGeneral.mohar_neg_tail_lt
  - MoharGeneral.mohar_lower_bound
  - MoharGeneral.mohar_median_bounds
  - MoharGeneral.mohar_median_abs_bounds
  - MoharGeneral.mohar_median_abs_bounds_fin
  - MoharGeneral.mohar_median_abs_bounds_ge_two
  - MoharGeneral.mohar_median_abs_bounds_ge_two_fin
  - MoharExtensions.petersenRook_degree_sum
  - MoharExtensions.petersenRook_average_degree
  - MoharExtensions.petersenRook_average_degree_range
  - MoharExtensions.petersenRookVector_eigen
  - MoharExtensions.petersenRookVector_independent
  - MoharExtensions.petersenRook_card_eigenvalues_le_neg_two
  - MoharExtensions.petersenRook_lower_median_le_neg_two
  - MoharExtensions.conjecture64_disproved
  - MoharExtensions.not_conjecture64
  - MoharExtensions.connectedWitness_connected
  - MoharExtensions.connectedWitness_degree_sum
  - MoharExtensions.connectedWitness_average_degree
  - MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_eq_neg_two
  - MoharExtensions.conjecture64_connected_disproved
  - MoharExtensions.not_conjecture64_connected
  - MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces
  - MoharExtensions.girth7_adjacency_moments
  - MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths
  - MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two
  - MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
  - MoharExtensions.card_eigenvalue_tail_add_finrank_le
  - MoharExtensions.card_eigenvalue_tail_le_compl
  - MoharExtensions.median_abs_le_of_principal_form
  - MoharExtensions.lower_median_of_principal_form
  - MoharExtensions.lower_median_ge_neg_one_of_induced_cliques
  - MoharExtensions.median_abs_le_of_weighted_adjacency
  - MoharExtensions.median_abs_le_sqrt_two_of_induced_paths
  - MoharExtensions.block_tail_le_of_one_vector
  - MoharExtensions.median_abs_le_of_independent_part_vector
  - MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference
  - MoharExtensions.cubic_adjacency_tail_counts
  - MoharExtensions.edgeIncidence_mul_transpose
  - MoharExtensions.edgeIncidence_transpose_mul
  - MoharExtensions.lineGraph_median_abs_le_seven_fifths
  - MoharExtensions.squareFree_regular_fourth_diag
  - MoharExtensions.cubic_squareFree_fourth_trace
  - MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths
  - MoharExtensions.projectivePlanePolynomial_diagonal_zero
  - MoharExtensions.projectivePlanePolynomial_indefinite
  - MoharExtensions.degreeEight_moment_matching_tail_obstruction
  - MoharExtensions.no_degreeEight_tail_majorant
  - MoharGeneral.bruck_ryser_order_six
  - MoharGeneral.not_hasProjectivePlane_six
  - MoharGeneral.projectivePlane_spectral_defect
  - MoharGeneral.mohar_non_pp_upper_gap
  - MoharGeneral.mohar_non_pp_triangle_free_lower_gap
  - MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap
  - MoharGeneral.mohar_d7_upper_gap
  - MoharGeneral.mohar_d7_triangle_free_lower_gap
  - MoharGeneral.mohar_d11_upper_gap
  - MoharGeneral.mohar_d11_triangle_free_lower_gap
```

- **`checks.symbol`**: All 64 registered FQNs resolve uniquely to public theorems across 8 modules (`D4.Main` 4, `General.MoharTheorem` 5, `General.MoharAllD` 2, `Extensions.Conjecture64Disproof` 9, `Extensions.Conjecture64Connected` 8, `Extensions.Conjecture62Girth` 5, `Extensions.Conjecture62Extensions` 21, `Extensions.NonProjectivePlaneGaps` 10), with zero `sorry`/`admit`/`axiom`/`native_decide` (reflective finite-degree certificates use kernel-checked `decide +kernel`). Zero-based median indices `⌊(n - 1)/2⌋` and `⌊n/2⌋` on descending `eigenvalues₀` match Mohar conventions. Theorems prove Mohar's conjecture unconditionally for all `d ≥ 2` (`|λ_h|, |λ_ℓ| ≤ √(d - 1)`), disconnected (`Petersen ⊔ (K_4 □ K_4)`, `d̄ = 63/13`) and connected (`E_8`-root 16-vertex, `d̄ = 39/8`) Conjecture 6.4 disproofs on `[63/13, 5)` and `[39/8, 5)`, quantitative gaps (`1/166723584` at `d = 4` connected non-bipartite, `1/47752317312` unconditional at `d = 7` via Bruck–Ryser order 6, `1/4572158008704` conditional on `¬ HasProjectivePlane 10` at `d = 11`), and Conjecture 6.2 structural bounds (`5/4` at girth `≥ 7`, `7/5` for sparse triangle-free and cubic line graphs, plus degree-`≤ 8` moment no-go).
- **`checks.premises`**: Finite nonempty simple undirected graphs with decidable adjacency and pointwise `degree v ≤ d`. `d = 2` is handled separately; `d ≥ 3` combines analytic large-`d` (`d ≥ 40`), perfect-square `d = k² + 1`, and finite reflective certificates. `HasProjectivePlane q` encodes a `(q² + q + 1)` 0/1 incidence matrix satisfying `N Nᵀ = q I + J` (`q = 6` refuted in Lean; `¬ HasProjectivePlane 10` passed as hypothesis for `d = 11`). Triangle-free lower gaps require `tr(A³) = 0`; `7/5` sparse-cycle bound requires the explicit trace budget `tr(A⁵)/10 + max(0, sixthTraceExcess)/12 ≤ (4/3)|V|`.
- **`checks.strength`** (`needs_revision`): **`needs_revision` (manuscript attribution/tooling wording; 0 broken Lean proofs)**: Mohar's `d ≥ 2` theorem, both Conjecture 6.4 disproofs, the quantitative gaps, and the Conjecture 6.2 structural bounds are faithfully proved, but three manuscript attribution errors in `paper/main.tex` require correction before `v2` re-audit: (1) **Equality vs inequality misattribution (`paper/main.tex:118`)**: labels the full disconnected Conjecture 6.4 statement including `λ_ℓ(G_0) = -2` as *Lean 4 verified*, whereas `Conjecture64Disproof.lean` registers only `petersenRook_lower_median_le_neg_two` (`≤ -2`, which suffices for the disproof; equality comes analytically from the paper's spectrum, unlike the connected witness which does prove `connectedWitness_lower_median_eq_neg_two`); (2) **Unformalized graph-to-moments bridge (`paper/main.tex:168, 781–795`)**: labels the 78-vertex girth-6 4-regular non-bipartite graph moment no-go as *Lean 4 verified*, whereas `Conjecture62Extensions.lean` hardcodes `degreeEightMoment = (78, 0, 312, 0, 2184, 0, 24624, 56, 343880)/78` without formalizing the 78-vertex graph or proving its girth, non-bipartiteness, or adjacency traces in Lean; (3) **Namespace count & non-existent scripts (`paper/main.tex:64, 823`)**: attributes `7` declarations to `MoharGeneral` and `53` to `MoharExtensions` (by FQN namespace, the 10 declarations in `Extensions/NonProjectivePlaneGaps.lean` live in `MoharGeneral`, so the actual namespace split is `17 / 43 / 4`, as `README.md` reconciles), and cites non-existent `verify_mohar.sh` and `verify_extensions.sh` scripts (actual entrypoints are `scripts/verify_axioms.sh` and `scripts/check_repo.py`).
- **`boundaries`**: **Actionable revision items**: (i) in `paper/main.tex:118`, distinguish Lean-verified `λ_ℓ(G_0) ≤ -2` from analytic `= -2`; (ii) in `paper/main.tex:168, 781–795`, mark the 78-vertex graph-to-moment computation as external/exact-rational while keeping the 10-point measure obstruction and LP-duality no-go as Lean-verified; (iii) in `paper/main.tex:64, 823`, fix the `17 / 43 / 4` namespace attribution (or label `7 / 53 / 4` explicitly as directory counts) and replace `verify_mohar.sh`/`verify_extensions.sh` with `scripts/verify_axioms.sh` and `scripts/check_repo.py`. Note: `paper/main.tex` already reports `Lean 4 (v4.36.0)` accurately. General Conjecture 6.2 (`√2`) remains open; positive Conjecture 6.4 regimes, sixth-moment weighted defect, and the `n ≤ 12` census are outside the 64 Lean declarations.
- **`evidence`**: Primary references: Companion paper `Conjectures/Mohar/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106438`; `DERIVATION.md`; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.D4.Main MoharD4.mohar_d4_neg_tail_lt_general MoharD4.mohar_d4_neg_tail_lt MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharTheorem \
  MoharGeneral.mohar_neg_tail_lt MoharGeneral.mohar_lower_bound MoharGeneral.mohar_median_bounds \
  MoharGeneral.mohar_median_abs_bounds MoharGeneral.mohar_median_abs_bounds_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharAllD MoharGeneral.mohar_median_abs_bounds_ge_two MoharGeneral.mohar_median_abs_bounds_ge_two_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Disproof \
  MoharExtensions.petersenRook_degree_sum MoharExtensions.petersenRook_average_degree MoharExtensions.petersenRook_average_degree_range \
  MoharExtensions.petersenRookVector_eigen MoharExtensions.petersenRookVector_independent MoharExtensions.petersenRook_card_eigenvalues_le_neg_two \
  MoharExtensions.petersenRook_lower_median_le_neg_two MoharExtensions.conjecture64_disproved MoharExtensions.not_conjecture64
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Connected \
  MoharExtensions.connectedWitness_connected MoharExtensions.connectedWitness_degree_sum MoharExtensions.connectedWitness_average_degree \
  MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two MoharExtensions.connectedWitness_lower_median_le_neg_two MoharExtensions.connectedWitness_lower_median_eq_neg_two \
  MoharExtensions.conjecture64_connected_disproved MoharExtensions.not_conjecture64_connected
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Girth \
  MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces MoharExtensions.girth7_adjacency_moments MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths \
  MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Extensions \
  MoharExtensions.card_eigenvalue_tail_add_finrank_le MoharExtensions.card_eigenvalue_tail_le_compl MoharExtensions.median_abs_le_of_principal_form \
  MoharExtensions.lower_median_of_principal_form MoharExtensions.lower_median_ge_neg_one_of_induced_cliques MoharExtensions.median_abs_le_of_weighted_adjacency \
  MoharExtensions.median_abs_le_sqrt_two_of_induced_paths MoharExtensions.block_tail_le_of_one_vector MoharExtensions.median_abs_le_of_independent_part_vector \
  MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference MoharExtensions.cubic_adjacency_tail_counts MoharExtensions.edgeIncidence_mul_transpose \
  MoharExtensions.edgeIncidence_transpose_mul MoharExtensions.lineGraph_median_abs_le_seven_fifths MoharExtensions.squareFree_regular_fourth_diag \
  MoharExtensions.cubic_squareFree_fourth_trace MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths MoharExtensions.projectivePlanePolynomial_diagonal_zero \
  MoharExtensions.projectivePlanePolynomial_indefinite MoharExtensions.degreeEight_moment_matching_tail_obstruction MoharExtensions.no_degreeEight_tail_majorant
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.NonProjectivePlaneGaps \
  MoharGeneral.bruck_ryser_order_six MoharGeneral.not_hasProjectivePlane_six MoharGeneral.projectivePlane_spectral_defect \
  MoharGeneral.mohar_non_pp_upper_gap MoharGeneral.mohar_non_pp_triangle_free_lower_gap MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap \
  MoharGeneral.mohar_d7_upper_gap MoharGeneral.mohar_d7_triangle_free_lower_gap MoharGeneral.mohar_d11_upper_gap \
  MoharGeneral.mohar_d11_triangle_free_lower_gap
```

## Appended v2 Re-Audit & Refresh Records (d3ab7113)

The ten independent dual-blind `v2` records below are anchored at `audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0` (PR #72 head, following PR #69, PR #70, and PR #71). Together they resolve all five prior `v1` companion-paper wording, reproducibility, and kernel-attribution catches, refresh the four untouched `9708f572` companion-paper suites while dropping global `PAPERS.md` from `watched_files` under the standing suite-local watch policy, and refresh `M4-W16-TransitionStateTheory` after PR #69's behavior-preserving `CollisionTheory.ModelAssumptions` refactor. Across all 10 entries (687 registered declarations), every registered FQN matches `formalization.yaml` verbatim with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`, bringing Tier-0 semantic-audit passing coverage to **39 / 39 (100.0%)** with **0 `needs_revision`**, **0 `stale`**, and **0 `pending`**.

### SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2


```yaml
record_id: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2
audit_kind: catalog_entry
entry_id: Conjecture-Muller-AtomicQ2-PowerThreshold
module: Conjectures/MullerQ2Atomic
watched_files:
  - Conjectures/MullerQ2Atomic/CHFContinuumDisproof.lean
  - Conjectures/MullerQ2Atomic/Main.lean
  - Conjectures/MullerQ2Atomic/MullerQ2NeonContinuum.lean
  - Conjectures/MullerQ2Atomic/MullerQ2ShellMechanism.lean
  - Conjectures/MullerQ2Atomic/PowerFunctionalSharpThreshold.lean
  - Conjectures/MullerQ2Atomic/DERIVATION.md
  - Conjectures/MullerQ2Atomic/README.md
  - Conjectures/MullerQ2Atomic/paper/main.tex
  - Conjectures/MullerQ2Atomic/paper/sections/01_introduction.tex
  - Conjectures/MullerQ2Atomic/paper/sections/02_setting.tex
  - Conjectures/MullerQ2Atomic/paper/sections/03_mechanism.tex
  - Conjectures/MullerQ2Atomic/paper/sections/04_main_theorem.tex
  - Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex
  - Conjectures/MullerQ2Atomic/paper/sections/06_power.tex
  - Conjectures/MullerQ2Atomic/paper/sections/07_verification.tex
  - Conjectures/MullerQ2Atomic/paper/sections/08_exploratory.tex
  - Conjectures/MullerQ2Atomic/paper/sections/09_discussion.tex
  - Conjectures/MullerQ2Atomic/paper/sections/10_ai_disclosure.tex
  - Conjectures/MullerQ2Atomic/paper/sections/11_data_availability.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 149
audited_declarations:
  - MullerQ2ShellMechanism.mp2Monopole_eq
  - MullerQ2ShellMechanism.mullerMonopole_square
  - MullerQ2ShellMechanism.mullerMonopole_lower
  - MullerQ2ShellMechanism.mullerMonopoleOpt_eq
  - MullerQ2ShellMechanism.mullerMonopole_minimum
  - MullerQ2ShellMechanism.monopole_muller_minus_mp2
  - MullerQ2ShellMechanism.monopole_gap_zero_at_K1
  - MullerQ2ShellMechanism.monopole_gap_pos_of_two_le
  - MullerQ2ShellMechanism.monopole_mp2_ratio
  - MullerQ2ShellMechanism.resolvent_identity
  - MullerQ2ShellMechanism.resolvent_residual_upper
  - MullerQ2ShellMechanism.resolvent_muller_lower
  - MullerQ2ShellMechanism.sylvester_equation
  - MullerQ2ShellMechanism.sylvester_minimum
  - MullerQ2ShellMechanism.sylvester_posSemidef
  - MullerQ2ShellMechanism.centrifugal_comparison
  - MullerQ2ShellMechanism.high_l_telescoping
  - MullerQ2ShellMechanism.high_l_sum_bound
  - MullerQ2ShellMechanism.hydrogenic_slater_condon_table
  - MullerQ2ShellMechanism.mullerN2Core_eq
  - MullerQ2ShellMechanism.neon_closed_shell_agrees
  - MullerQ2ShellMechanism.neon_first_order_energy_exact
  - MullerQ2ShellMechanism.neon_zeroth_order_energy_exact
  - MullerQ2ShellMechanism.li_fci_levels_exact
  - MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal
  - MullerQ2ShellMechanism.li_fci_energy_exact
  - MullerQ2ShellMechanism.li_fci_ground_energy
  - MullerQ2ShellMechanism.li_muller_strictly_below_fci
  - CHFContinuumDisproof.occupation_split
  - CHFContinuumDisproof.occupation_polynomial
  - CHFContinuumDisproof.occupation_le_sqrt
  - CHFContinuumDisproof.finite_rank_functional_ordering
  - CHFContinuumDisproof.single_site_self_interaction
  - CHFContinuumDisproof.single_site_self_interaction_neg
  - CHFContinuumDisproof.ims_gradient_identity
  - CHFContinuumDisproof.ims_differentiated_partition
  - CHFContinuumDisproof.ims_trigonometric_gradient
  - CHFContinuumDisproof.ims_trigonometric_partition_derivatives
  - CHFContinuumDisproof.ims_pointwise_quadratic_form
  - CHFContinuumDisproof.hydrogen_ims_lower
  - CHFContinuumDisproof.ims_integrated_quadratic_form
  - CHFContinuumDisproof.hydrogen_radial_moment
  - CHFContinuumDisproof.hydrogen_1s_direct_radial_integral
  - CHFContinuumDisproof.hydrogen_transition_radial_integral
  - CHFContinuumDisproof.sto_spin_trial_expansion
  - CHFContinuumDisproof.sto_trial_formula
  - CHFContinuumDisproof.sto_trial_strict_upper
  - CHFContinuumDisproof.pi_lt_twenty_two_sevenths
  - CHFContinuumDisproof.ims_rational_lower
  - CHFContinuumDisproof.sto_ims_gap_20
  - CHFContinuumDisproof.sto_ims_gap_24
  - CHFContinuumDisproof.sto_ims_gap_32
  - CHFContinuumDisproof.sto_ims_gap_48
  - CHFContinuumDisproof.sto_ims_gap_64
  - CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof
  - CHFContinuumDisproof.chf_h2plus_continuum_at_twenty
  - CHFContinuumDisproof.hydrogen_trial_expansion
  - CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper
  - CHFContinuumDisproof.neutral_hydrogen_exact_ground
  - CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof
  - CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral
  - CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral
  - CHFContinuumDisproof.exp_neg_nat_upper
  - CHFContinuumDisproof.hydrogen_cutoff_tail_bounds
  - CHFContinuumDisproof.hydrogen_cutoff_errors
  - CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth
  - CHFContinuumDisproof.hydrogen_cutoff_exchange_lower
  - CHFContinuumDisproof.cutoff_hydrogen_site_upper
  - CHFContinuumDisproof.neutral_h2_intersite_kernel
  - CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof
  - CHFContinuumDisproof.neutral_h2_gap_positive
  - PowerFunctionalSharpThreshold.power_young_minimum
  - PowerFunctionalSharpThreshold.power_young_scaled
  - PowerFunctionalSharpThreshold.chf_rounding_strict
  - PowerFunctionalSharpThreshold.chf_rounding_nonneg
  - PowerFunctionalSharpThreshold.low_energy_excess
  - PowerFunctionalSharpThreshold.tail_power_trace
  - PowerFunctionalSharpThreshold.leading_two_trace_bound
  - PowerFunctionalSharpThreshold.chf_correction_trace_weights
  - PowerFunctionalSharpThreshold.power_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.chf_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.pair_coupling_radial_formula
  - PowerFunctionalSharpThreshold.pair_drop_exact
  - PowerFunctionalSharpThreshold.rayleigh_quotient_drop
  - PowerFunctionalSharpThreshold.hf_square_completion
  - PowerFunctionalSharpThreshold.radial_response_slope_upper
  - PowerFunctionalSharpThreshold.hf_reference_lower_scaled
  - PowerFunctionalSharpThreshold.centered_rayleigh_quotient
  - PowerFunctionalSharpThreshold.two_determinant_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf
  - PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty
  - PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof
  - PowerFunctionalSharpThreshold.power_functional_alpha_one
  - PowerFunctionalSharpThreshold.chf_he_like_gap_positive
  - PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters
  - PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths
  - PowerFunctionalSharpThreshold.power_gap_positive
  - MullerQ2NeonContinuum.loss_constants
  - MullerQ2NeonContinuum.offset_constants
  - MullerQ2NeonContinuum.spectral_gap
  - MullerQ2NeonContinuum.shifted_kinetic_form
  - MullerQ2NeonContinuum.localization_norms
  - MullerQ2NeonContinuum.trace_sqrt_bound
  - MullerQ2NeonContinuum.core_coulomb
  - MullerQ2NeonContinuum.prelocalization
  - MullerQ2NeonContinuum.prelocalization_quadratic
  - MullerQ2NeonContinuum.localized_quadratic_loss
  - MullerQ2NeonContinuum.localized_spectral_cut
  - MullerQ2NeonContinuum.rounding
  - MullerQ2NeonContinuum.rounding_angular_multiplicities
  - MullerQ2NeonContinuum.rounding_norms
  - MullerQ2NeonContinuum.exchange_monotonicity
  - MullerQ2NeonContinuum.virtual_projection_identity
  - MullerQ2NeonContinuum.virtual_projection
  - MullerQ2NeonContinuum.virtual_remainder
  - MullerQ2NeonContinuum.virtual_square_completion
  - MullerQ2NeonContinuum.singles_projection_identity
  - MullerQ2NeonContinuum.singles_projection
  - MullerQ2NeonContinuum.singles_remainder
  - MullerQ2NeonContinuum.singles_square_completion
  - MullerQ2NeonContinuum.angular_tail_constant
  - MullerQ2NeonContinuum.angular_tail_sum
  - MullerQ2NeonContinuum.muller_sturmian_offsets
  - MullerQ2NeonContinuum.muller_angular_tail
  - MullerQ2NeonContinuum.muller_lower_scaled
  - MullerQ2NeonContinuum.shifted_ten_electron_form
  - MullerQ2NeonContinuum.exact_trial_interaction_bound
  - MullerQ2NeonContinuum.ten_electron_pair_bound
  - MullerQ2NeonContinuum.trial_receipt_constants
  - MullerQ2NeonContinuum.exact_trial_certificate
  - MullerQ2NeonContinuum.trial_rayleigh_identity
  - MullerQ2NeonContinuum.normalized_offset_upper
  - MullerQ2NeonContinuum.exact_trial_rayleigh_upper
  - MullerQ2NeonContinuum.NeonContinuumModel.muller_lower
  - MullerQ2NeonContinuum.NeonContinuumModel.exact_upper
  - MullerQ2NeonContinuum.finite_charge_cutoff
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic
  - MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

- **`checks.symbol`**: All 149 registered FQNs across the four proof modules (`MullerQ2ShellMechanism` 28, `CHFContinuumDisproof` 43, `PowerFunctionalSharpThreshold` 35, `MullerQ2NeonContinuum` 43) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All five suite Lean modules, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`, and the 149-declaration registration list in `formalization.yaml` is unchanged.
- **`checks.premises`**: Unchanged from `v1`: neon-like disproof theorems consume `NeonContinuumModel` and `Z ≥ 933035176847` (`MullerQ2NeonContinuum.lean:40, 1006, 1086`); CHF continuum upper-bound disproofs consume `HydrogenIMSData`, `HydrogenSTOData`, and strict gap hypotheses (`CHFContinuumDisproof.lean:331–356`); two-electron lower-bound and power-functional threshold theorems consume `HeLikeContinuumModel` (`PowerFunctionalSharpThreshold.lean:572, 861, 871, 894`), with explicit nonvacuity witnesses (`neon_continuum_model_nonvacuous`, `heLikeContinuumModel_nonempty`).
- **`checks.strength`**: All `v1` documentary, physical-wording, and reproducibility catches are resolved at `d3ab7113` (PR #70 + PR #72) with zero new inaccuracies: (1) `formalization.yaml:1725`, `PAPERS.md:44`, `DERIVATION.md:1`, and `README.md` now explicitly qualify the two-sided CHF continuum disproofs and power-functional violation thresholds (`α ∈ (1/2, 1]`) as conditional on the continuum-model interfaces and cite Frank–Lieb–Seiringer–Siedentop (2007) Prop. 12 for the external `α = 1/2` endpoint; (2) `paper/sections/05_chf.tex:58–61` replaces the erroneous "no spatial overlap" claim with the physically accurate statement that the two `1s` spatial orbitals have nonzero spatial overlap while opposite spins render the spin orbitals orthogonal so cross-centre exchange vanishes; (3) all stale `Lean v4.34.1` references in `07_verification.tex` and `11_data_availability.tex` are updated to `v4.36.0` (0 suite-wide hits remaining); and (4) `07_verification.tex` and `11_data_availability.tex` now accurately describe the actual per-declaration `[standard_only]` + `cmp` output of `scripts/verify_axioms.sh` (without a fabricated `PASS` summary line), reflect that the four proof modules sit directly under `Conjectures/MullerQ2Atomic/` (not a `Lean/` subdirectory) with rational endpoints embedded in `MullerQ2NeonContinuum.lean`, and separate runnable in-repo Lean verification from non-distributed external Sturmian/finite-`Z` Python workflows.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: the continuum disproofs quantify over abstract model interfaces rather than formalizing the `N`-electron Schrödinger operator; the nonemptiness witnesses establish algebraic consistency rather than instantiating a physical Coulomb atom; the `α = 1/2` lower-bound endpoint relies externally on FLSS (2007) Prop. 12; and the external 105-digit Sturmian / finite-`Z` certificate generators (`sturmian.py`, `finite_z.py`, `verify_finite_z_chain.py`) are not distributed in-tree.
- **`evidence`**: Primary references: Companion paper `Conjectures/MullerQ2Atomic/paper/main.tex` and `sections/01–11*.tex` (Zenodo DOI `10.5281/zenodo.25106416`); Frank, Lieb, Seiringer & Siedentop (2007), Prop. 12. Diff `620b4b4b..d3ab7113` touches only `DERIVATION.md`, `README.md`, `paper/sections/{05_chf,07_verification,11_data_availability}.tex`, and the entry title in `formalization.yaml` (0 `.lean` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2ShellMechanism \
  MullerQ2ShellMechanism.mp2Monopole_eq MullerQ2ShellMechanism.mullerMonopole_square MullerQ2ShellMechanism.mullerMonopole_lower \
  MullerQ2ShellMechanism.mullerMonopoleOpt_eq MullerQ2ShellMechanism.mullerMonopole_minimum MullerQ2ShellMechanism.monopole_muller_minus_mp2 \
  MullerQ2ShellMechanism.monopole_gap_zero_at_K1 MullerQ2ShellMechanism.monopole_gap_pos_of_two_le MullerQ2ShellMechanism.monopole_mp2_ratio \
  MullerQ2ShellMechanism.resolvent_identity MullerQ2ShellMechanism.resolvent_residual_upper MullerQ2ShellMechanism.resolvent_muller_lower \
  MullerQ2ShellMechanism.sylvester_equation MullerQ2ShellMechanism.sylvester_minimum MullerQ2ShellMechanism.sylvester_posSemidef \
  MullerQ2ShellMechanism.centrifugal_comparison MullerQ2ShellMechanism.high_l_telescoping MullerQ2ShellMechanism.high_l_sum_bound \
  MullerQ2ShellMechanism.hydrogenic_slater_condon_table MullerQ2ShellMechanism.mullerN2Core_eq MullerQ2ShellMechanism.neon_closed_shell_agrees \
  MullerQ2ShellMechanism.neon_first_order_energy_exact MullerQ2ShellMechanism.neon_zeroth_order_energy_exact MullerQ2ShellMechanism.li_fci_levels_exact \
  MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal MullerQ2ShellMechanism.li_fci_energy_exact MullerQ2ShellMechanism.li_fci_ground_energy \
  MullerQ2ShellMechanism.li_muller_strictly_below_fci
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.CHFContinuumDisproof \
  CHFContinuumDisproof.occupation_split CHFContinuumDisproof.occupation_polynomial CHFContinuumDisproof.occupation_le_sqrt \
  CHFContinuumDisproof.finite_rank_functional_ordering CHFContinuumDisproof.single_site_self_interaction CHFContinuumDisproof.single_site_self_interaction_neg \
  CHFContinuumDisproof.ims_gradient_identity CHFContinuumDisproof.ims_differentiated_partition CHFContinuumDisproof.ims_trigonometric_gradient \
  CHFContinuumDisproof.ims_trigonometric_partition_derivatives CHFContinuumDisproof.ims_pointwise_quadratic_form CHFContinuumDisproof.hydrogen_ims_lower \
  CHFContinuumDisproof.ims_integrated_quadratic_form CHFContinuumDisproof.hydrogen_radial_moment CHFContinuumDisproof.hydrogen_1s_direct_radial_integral \
  CHFContinuumDisproof.hydrogen_transition_radial_integral CHFContinuumDisproof.sto_spin_trial_expansion CHFContinuumDisproof.sto_trial_formula \
  CHFContinuumDisproof.sto_trial_strict_upper CHFContinuumDisproof.pi_lt_twenty_two_sevenths CHFContinuumDisproof.ims_rational_lower \
  CHFContinuumDisproof.sto_ims_gap_20 CHFContinuumDisproof.sto_ims_gap_24 CHFContinuumDisproof.sto_ims_gap_32 \
  CHFContinuumDisproof.sto_ims_gap_48 CHFContinuumDisproof.sto_ims_gap_64 CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof \
  CHFContinuumDisproof.chf_h2plus_continuum_at_twenty CHFContinuumDisproof.hydrogen_trial_expansion CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper \
  CHFContinuumDisproof.neutral_hydrogen_exact_ground CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral \
  CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral CHFContinuumDisproof.exp_neg_nat_upper CHFContinuumDisproof.hydrogen_cutoff_tail_bounds \
  CHFContinuumDisproof.hydrogen_cutoff_errors CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth CHFContinuumDisproof.hydrogen_cutoff_exchange_lower \
  CHFContinuumDisproof.cutoff_hydrogen_site_upper CHFContinuumDisproof.neutral_h2_intersite_kernel CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof \
  CHFContinuumDisproof.neutral_h2_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.PowerFunctionalSharpThreshold \
  PowerFunctionalSharpThreshold.power_young_minimum PowerFunctionalSharpThreshold.power_young_scaled PowerFunctionalSharpThreshold.chf_rounding_strict \
  PowerFunctionalSharpThreshold.chf_rounding_nonneg PowerFunctionalSharpThreshold.low_energy_excess PowerFunctionalSharpThreshold.tail_power_trace \
  PowerFunctionalSharpThreshold.leading_two_trace_bound PowerFunctionalSharpThreshold.chf_correction_trace_weights PowerFunctionalSharpThreshold.power_natural_orbital_rounding \
  PowerFunctionalSharpThreshold.chf_natural_orbital_rounding PowerFunctionalSharpThreshold.pair_coupling_radial_formula PowerFunctionalSharpThreshold.pair_drop_exact \
  PowerFunctionalSharpThreshold.rayleigh_quotient_drop PowerFunctionalSharpThreshold.hf_square_completion PowerFunctionalSharpThreshold.radial_response_slope_upper \
  PowerFunctionalSharpThreshold.hf_reference_lower_scaled PowerFunctionalSharpThreshold.centered_rayleigh_quotient PowerFunctionalSharpThreshold.two_determinant_reference_upper \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty \
  PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof PowerFunctionalSharpThreshold.power_functional_alpha_one PowerFunctionalSharpThreshold.chf_he_like_gap_positive \
  PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds \
  PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths PowerFunctionalSharpThreshold.power_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.loss_constants MullerQ2NeonContinuum.offset_constants MullerQ2NeonContinuum.spectral_gap \
  MullerQ2NeonContinuum.shifted_kinetic_form MullerQ2NeonContinuum.localization_norms MullerQ2NeonContinuum.trace_sqrt_bound \
  MullerQ2NeonContinuum.core_coulomb MullerQ2NeonContinuum.prelocalization MullerQ2NeonContinuum.prelocalization_quadratic \
  MullerQ2NeonContinuum.localized_quadratic_loss MullerQ2NeonContinuum.localized_spectral_cut MullerQ2NeonContinuum.rounding \
  MullerQ2NeonContinuum.rounding_angular_multiplicities MullerQ2NeonContinuum.rounding_norms MullerQ2NeonContinuum.exchange_monotonicity \
  MullerQ2NeonContinuum.virtual_projection_identity MullerQ2NeonContinuum.virtual_projection MullerQ2NeonContinuum.virtual_remainder \
  MullerQ2NeonContinuum.virtual_square_completion MullerQ2NeonContinuum.singles_projection_identity MullerQ2NeonContinuum.singles_projection \
  MullerQ2NeonContinuum.singles_remainder MullerQ2NeonContinuum.singles_square_completion MullerQ2NeonContinuum.angular_tail_constant \
  MullerQ2NeonContinuum.angular_tail_sum MullerQ2NeonContinuum.muller_sturmian_offsets MullerQ2NeonContinuum.muller_angular_tail \
  MullerQ2NeonContinuum.muller_lower_scaled MullerQ2NeonContinuum.shifted_ten_electron_form MullerQ2NeonContinuum.exact_trial_interaction_bound \
  MullerQ2NeonContinuum.ten_electron_pair_bound MullerQ2NeonContinuum.trial_receipt_constants MullerQ2NeonContinuum.exact_trial_certificate \
  MullerQ2NeonContinuum.trial_rayleigh_identity MullerQ2NeonContinuum.normalized_offset_upper MullerQ2NeonContinuum.exact_trial_rayleigh_upper \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower MullerQ2NeonContinuum.NeonContinuumModel.exact_upper MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

### SA-Conjecture-2DLJ5to7-GlobalOptimality-v2


```yaml
record_id: SA-Conjecture-2DLJ5to7-GlobalOptimality-v2
audit_kind: catalog_entry
entry_id: Conjecture-2DLJ5to7-GlobalOptimality
module: Conjectures/MorseAnd2DLJ
watched_files:
  - Conjectures/MorseAnd2DLJ/GeneralRigidityUniqueness.lean
  - Conjectures/MorseAnd2DLJ/GeneralSoundnessKernel.lean
  - Conjectures/MorseAnd2DLJ/LJ2DSeparationAndWitness.lean
  - Conjectures/MorseAnd2DLJ/Main.lean
  - Conjectures/MorseAnd2DLJ/MorseSeparationAndTransition.lean
  - Conjectures/MorseAnd2DLJ/DERIVATION.md
  - Conjectures/MorseAnd2DLJ/README.md
  - Conjectures/MorseAnd2DLJ/certificates/manifest.json
  - Conjectures/MorseAnd2DLJ/certificates/master_lj2d_4_7_report.json
  - Conjectures/MorseAnd2DLJ/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-2DLJ5to7-GlobalOptimality-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 106
audited_declarations:
  - GeneralSoundnessKernel.edge_inner_eq_sqDist
  - GeneralSoundnessKernel.traceless_tensor_gram_sum_squares
  - GeneralSoundnessKernel.traceless_tensor_gram_psd
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3
  - GeneralSoundnessKernel.lifted_tensor_entry_eq
  - GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - GeneralSoundnessKernel.centered_gram_psd
  - GeneralSoundnessKernel.centered_gram_sqDist
  - GeneralSoundnessKernel.centered_gram_eq_double_centered
  - GeneralSoundnessKernel.double_centered_distance_psd
  - GeneralSoundnessKernel.centered_gram_trace_sq_le
  - GeneralSoundnessKernel.sum_sqDist
  - GeneralSoundnessKernel.sum_sqDist_sq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.shor_lift_psd
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound
  - GeneralSoundnessKernel.farkas_infeasibility_sound
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual
  - GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual
  - GeneralSoundnessKernel.unordered_pairs_card
  - GeneralSoundnessKernel.energy_ge_weak_edge_count
  - GeneralSoundnessKernel.weak_edge_count_le
  - GeneralSoundnessKernel.retained_pairs_card
  - GeneralSoundnessKernel.incident_pairs_card
  - GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
  - GeneralRigidityUniqueness.projector_frobenius_contraction
  - GeneralRigidityUniqueness.gram_from_squared_distances
  - GeneralRigidityUniqueness.gram_frob_le_half_dist_sq
  - GeneralRigidityUniqueness.gram_diff_eq_sym_product
  - GeneralRigidityUniqueness.sym_product_frobenius_lower
  - GeneralRigidityUniqueness.procrustes_configuration_gram_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_square_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_lower
  - GeneralRigidityUniqueness.procrustes_midpoint_gram_lower
  - GeneralRigidityUniqueness.procrustes_displacement_bound
  - GeneralRigidityUniqueness.orthogonal_group_isCompact
  - GeneralRigidityUniqueness.exists_orthogonal_procrustes
  - GeneralRigidityUniqueness.procrustes_cross_posSemidef
  - GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - GeneralRigidityUniqueness.procrustes_gram_bound
  - GeneralRigidityUniqueness.procrustes_displacement_le_gram_error
  - GeneralRigidityUniqueness.centered_center
  - GeneralRigidityUniqueness.gram_center
  - GeneralRigidityUniqueness.procrustes_glue_of_gram_bound
  - GeneralRigidityUniqueness.congruent_collisionFree
  - GeneralRigidityUniqueness.procrustes_glue_of_distance_bound
  - GeneralRigidityUniqueness.pairEnergy_symmetryInvariant
  - GeneralRigidityUniqueness.taylor_second_order_integral_remainder
  - GeneralRigidityUniqueness.taylor_second_order_integral_coercivity
  - GeneralRigidityUniqueness.gershgorin_lower_bound
  - GeneralRigidityUniqueness.gershgorin_posDef
  - GeneralRigidityUniqueness.sliced_hessian_integral_coercivity
  - GeneralRigidityUniqueness.sliced_hessian_strict_minimum
  - GeneralRigidityUniqueness.isOpen_collisionFree
  - GeneralRigidityUniqueness.congruent_globalMinimizer
  - GeneralRigidityUniqueness.global_minimizer_stationary
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
  - LJ2DSeparationAndWitness.ljPair_ge_neg_one
  - LJ2DSeparationAndWitness.ljPair_strictAntiOn
  - LJ2DSeparationAndWitness.ljPair_strictMonoOn
  - LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff
  - LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches
  - LJ2DSeparationAndWitness.ljPair_eliminates_short_weak
  - LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique
  - LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
  - LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound
  - LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin
  - LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance
  - LJ2DSeparationAndWitness.lj2d_stationary_virial_zero
  - LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
  - MorseSeparationAndTransition.morsePair_ge_neg_one
  - MorseSeparationAndTransition.morsePair_eq_neg_one_iff
  - MorseSeparationAndTransition.morsePair_strictAntiOn
  - MorseSeparationAndTransition.morsePair_strictMonoOn
  - MorseSeparationAndTransition.morseU_sq_hasDerivAt
  - MorseSeparationAndTransition.morseU_sq_second_deriv
  - MorseSeparationAndTransition.morseU_sq_second_deriv_pos
  - MorseSeparationAndTransition.morseU_sq_strictConvexOn
  - MorseSeparationAndTransition.exp_taylor_lower_bound
  - MorseSeparationAndTransition.exp_taylor_upper_bound
  - MorseSeparationAndTransition.morse4_global_min_and_unique
  - MorseSeparationAndTransition.morse4_tetrahedron_attains
  - MorseSeparationAndTransition.morse_sublevel_star_budget_rmin
  - MorseSeparationAndTransition.morse_stationary_virial_zero
  - MorseSeparationAndTransition.morse_stationary_axial_force_balance
  - MorseSeparationAndTransition.morse8_witnesses_collisionFree
  - MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound
  - MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound
  - MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs
  - MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d
  - MorseSeparationAndTransition.exists_morse8_energy_crossover
  - MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs
  - MorseSeparationAndTransition.morse8_structural_phase_transition
```

- **`checks.symbol`**: All 106 registered FQNs across the four modules (`GeneralSoundnessKernel` 31, `GeneralRigidityUniqueness` 33, `LJ2DSeparationAndWitness` 19, `MorseSeparationAndTransition` 23 — 83 planar + 23 Morse) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All five Lean files, both JSON certificate metadata files, this entry's block in `formalization.yaml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `sliced_hessian_strict_minimum` (`GeneralRigidityUniqueness.lean:1074`) operates on abstract `{E}`, `{Y}`, `SlicedHessianCertificate`, `Stationary`, and `rigidSlice` without a `CollisionFree` hypothesis; `GlobalMinimizer` and the two global-uniqueness assembly theorems (`GeneralRigidityUniqueness.lean:1104, 1135, 1158`) restrict competitors to `CollisionFree` and require exclusion/localization hypotheses; `lj2d_sublevel_star_budget_rmin` (`LJ2DSeparationAndWitness.lean:374`) is likewise collision-insensitive.
- **`checks.strength`**: All `v1` manuscript precision and reproducibility catches are resolved at `d3ab7113` (PR #70 + PR #72) with independent source verification: (1) `paper/main.tex:78` and conclusion (`main.tex:653`) now restrict `C_s` on `LJ_5`/`LJ_6` to the reference geometries and state explicitly that exact point-group certification in Layer B is performed only for `N = 7` (`C_6v`), matching `certificates/master_lj2d_4_7_report.json` (`point_group: null` for levels 4–6 and `"C6v"` for level 7); (2) `paper/main.tex:605–607` scopes `CollisionFree` accurately to the configuration-level global-minimality, witness, uniqueness-assembly, and collision-sensitive energy/separation theorems while explicitly noting that abstract rigidity, sliced-Hessian coercivity, and `lj2d_sublevel_star_budget_rmin` do not carry `CollisionFree`; (3) all stale `Lean 4.34.1` strings are updated to `v4.36.0` (0 suite-wide hits remaining); and (4) `paper/main.tex:613–646` accurately distinguishes the two metadata files tracked in-tree (`certificates/manifest.json`, `certificates/master_lj2d_4_7_report.json`) from the 198 certificate bodies (194 compressed + 4 level files) and `lj2d/verify_lj2d_4_7.py` awaiting external Zenodo deposit, while specifying the exact Lake target and per-module `verify_axioms.sh` arguments.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: global optimality for `N = 5, 6, 7`—and exact `E_7^*` / `C_6v` point-group certification specifically for `N = 7`—combine the conditional Layer A Lean assembly theorems with the external 198-certificate solver-free Python replay (author-run `total_failures: 0` recorded in `master_lj2d_4_7_report.json`; full Layer B replay is not runnable from this checkout alone); the paper's "83 public theorems" count refers to the three planar modules (`31 + 33 + 19`), excluding the 23 registered Morse declarations.
- **`evidence`**: Primary references: Companion paper `Conjectures/MorseAnd2DLJ/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106421`; `DERIVATION.md`; `certificates/master_lj2d_4_7_report.json`). Diff `620b4b4b..d3ab7113` within the suite touches strictly `paper/main.tex` (0 `.lean`, 0 `.json`, 0 `formalization.yaml` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel \
  GeneralSoundnessKernel.edge_inner_eq_sqDist GeneralSoundnessKernel.traceless_tensor_gram_sum_squares GeneralSoundnessKernel.traceless_tensor_gram_psd \
  GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2 GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3 GeneralSoundnessKernel.lifted_tensor_entry_eq \
  GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg GeneralSoundnessKernel.centered_gram_psd GeneralSoundnessKernel.centered_gram_sqDist \
  GeneralSoundnessKernel.centered_gram_eq_double_centered GeneralSoundnessKernel.double_centered_distance_psd GeneralSoundnessKernel.centered_gram_trace_sq_le \
  GeneralSoundnessKernel.sum_sqDist GeneralSoundnessKernel.sum_sqDist_sq GeneralSoundnessKernel.rank_d_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3 GeneralSoundnessKernel.shor_lift_psd \
  GeneralSoundnessKernel.lp_sdp_dual_certificate_sound GeneralSoundnessKernel.farkas_infeasibility_sound GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual \
  GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual GeneralSoundnessKernel.unordered_pairs_card GeneralSoundnessKernel.energy_ge_weak_edge_count \
  GeneralSoundnessKernel.weak_edge_count_le GeneralSoundnessKernel.retained_pairs_card GeneralSoundnessKernel.incident_pairs_card \
  GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness \
  GeneralRigidityUniqueness.projector_frobenius_contraction GeneralRigidityUniqueness.gram_from_squared_distances GeneralRigidityUniqueness.gram_frob_le_half_dist_sq \
  GeneralRigidityUniqueness.gram_diff_eq_sym_product GeneralRigidityUniqueness.sym_product_frobenius_lower GeneralRigidityUniqueness.procrustes_configuration_gram_lower \
  GeneralRigidityUniqueness.procrustes_cross_gram_square_lower GeneralRigidityUniqueness.procrustes_cross_gram_lower GeneralRigidityUniqueness.procrustes_midpoint_gram_lower \
  GeneralRigidityUniqueness.procrustes_displacement_bound GeneralRigidityUniqueness.orthogonal_group_isCompact GeneralRigidityUniqueness.exists_orthogonal_procrustes \
  GeneralRigidityUniqueness.procrustes_cross_posSemidef GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions GeneralRigidityUniqueness.procrustes_gram_bound \
  GeneralRigidityUniqueness.procrustes_displacement_le_gram_error GeneralRigidityUniqueness.centered_center GeneralRigidityUniqueness.gram_center \
  GeneralRigidityUniqueness.procrustes_glue_of_gram_bound GeneralRigidityUniqueness.congruent_collisionFree GeneralRigidityUniqueness.procrustes_glue_of_distance_bound \
  GeneralRigidityUniqueness.pairEnergy_symmetryInvariant GeneralRigidityUniqueness.taylor_second_order_integral_remainder GeneralRigidityUniqueness.taylor_second_order_integral_coercivity \
  GeneralRigidityUniqueness.gershgorin_lower_bound GeneralRigidityUniqueness.gershgorin_posDef GeneralRigidityUniqueness.sliced_hessian_integral_coercivity \
  GeneralRigidityUniqueness.sliced_hessian_strict_minimum GeneralRigidityUniqueness.isOpen_collisionFree GeneralRigidityUniqueness.congruent_globalMinimizer \
  GeneralRigidityUniqueness.global_minimizer_stationary GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness \
  LJ2DSeparationAndWitness.ljPair_ge_neg_one LJ2DSeparationAndWitness.ljPair_strictAntiOn LJ2DSeparationAndWitness.ljPair_strictMonoOn \
  LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches LJ2DSeparationAndWitness.ljPair_eliminates_short_weak \
  LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique LJ2DSeparationAndWitness.lj2d_3_equilateral_witness LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin \
  LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance LJ2DSeparationAndWitness.lj2d_stationary_virial_zero \
  LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition \
  MorseSeparationAndTransition.morsePair_ge_neg_one MorseSeparationAndTransition.morsePair_eq_neg_one_iff MorseSeparationAndTransition.morsePair_strictAntiOn \
  MorseSeparationAndTransition.morsePair_strictMonoOn MorseSeparationAndTransition.morseU_sq_hasDerivAt MorseSeparationAndTransition.morseU_sq_second_deriv \
  MorseSeparationAndTransition.morseU_sq_second_deriv_pos MorseSeparationAndTransition.morseU_sq_strictConvexOn MorseSeparationAndTransition.exp_taylor_lower_bound \
  MorseSeparationAndTransition.exp_taylor_upper_bound MorseSeparationAndTransition.morse4_global_min_and_unique MorseSeparationAndTransition.morse4_tetrahedron_attains \
  MorseSeparationAndTransition.morse_sublevel_star_budget_rmin MorseSeparationAndTransition.morse_stationary_virial_zero MorseSeparationAndTransition.morse_stationary_axial_force_balance \
  MorseSeparationAndTransition.morse8_witnesses_collisionFree MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound \
  MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d MorseSeparationAndTransition.exists_morse8_energy_crossover \
  MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs MorseSeparationAndTransition.morse8_structural_phase_transition
```

### SA-Conjecture-CatalysisHopf-ERK-v2


```yaml
record_id: SA-Conjecture-CatalysisHopf-ERK-v2
audit_kind: catalog_entry
entry_id: Conjecture-CatalysisHopf-ERK
module: Conjectures/CatalysisHopfERK
watched_files:
  - Conjectures/CatalysisHopfERK/ERK/CurveDifferentiation.lean
  - Conjectures/CatalysisHopfERK/ERK/Defs.lean
  - Conjectures/CatalysisHopfERK/ERK/Degree.lean
  - Conjectures/CatalysisHopfERK/ERK/Elimination.lean
  - Conjectures/CatalysisHopfERK/ERK/Frames.lean
  - Conjectures/CatalysisHopfERK/ERK/FullPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/FullStability.lean
  - Conjectures/CatalysisHopfERK/ERK/Gershgorin.lean
  - Conjectures/CatalysisHopfERK/ERK/IntervalMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/Jacobian.lean
  - Conjectures/CatalysisHopfERK/ERK/JacobianEntries.lean
  - Conjectures/CatalysisHopfERK/ERK/KineticMinor.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroStability.lean
  - Conjectures/CatalysisHopfERK/ERK/NegativeBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Nonphysical.lean
  - Conjectures/CatalysisHopfERK/ERK/ODE.lean
  - Conjectures/CatalysisHopfERK/ERK/PhysicalBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Quadratic.lean
  - Conjectures/CatalysisHopfERK/ERK/Reduction.lean
  - Conjectures/CatalysisHopfERK/ERK/RootIntervals.lean
  - Conjectures/CatalysisHopfERK/ERK/Sharpness.lean
  - Conjectures/CatalysisHopfERK/ERK/Slope.lean
  - Conjectures/CatalysisHopfERK/ERK/StabilitySign.lean
  - Conjectures/CatalysisHopfERK/ERK/StableCount.lean
  - Conjectures/CatalysisHopfERK/ERK/StableWitnesses.lean
  - Conjectures/CatalysisHopfERK/ERK/Statement.lean
  - Conjectures/CatalysisHopfERK/ERK/Stoichiometry.lean
  - Conjectures/CatalysisHopfERK/ERK/Tangents.lean
  - Conjectures/CatalysisHopfERK/ERK/UpperBound.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessFull.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessKonZero.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Certificates.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Counterexamples.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Crossing.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Defs.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Exclusions.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Hurwitz.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Minimality.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4MinimalRank2.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Simultaneous.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/NetLVReverseBimolecular.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/PlanarNetworks.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Spectral.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Statement.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/TwoSpeciesBoundary.lean
  - Conjectures/CatalysisHopfERK/Main.lean
  - Conjectures/CatalysisHopfERK/scripts/feliu_kaihnsa/Exclusions.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - Conjectures/CatalysisHopfERK/DERIVATION.md
  - Conjectures/CatalysisHopfERK/README.md
  - Conjectures/CatalysisHopfERK/paper/fig_kinase_curve.tex
  - Conjectures/CatalysisHopfERK/paper/fig_network.tex
  - Conjectures/CatalysisHopfERK/paper/main.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_left.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_right.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero_eigen.tex
  - Conjectures/CatalysisHopfERK/paper/tab_steady.tex
  - Conjectures/CatalysisHopfERK/paper/tab_summary.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-CatalysisHopf-ERK-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 102
audited_declarations:
  - CatalysisHopfERK.ERK.erkFull_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10
  - CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
  - CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
  - CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed
  - CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero
  - CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

- **`checks.symbol`**: All 102 registered FQNs (8 ERK theorems in `ERK/Statement.lean` + 94 Feliu–Kaihnsa theorem aliases in `FeliuKaihnsa/Certificates.lean` and `FeliuKaihnsa/Statement.lean` resolving through the local import graph to their public definitions) resolve uniquely with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All 55 watched Lean files (including `ChemPaperLib/Kinetics/{MassAction,Network}.lean`), this entry's block in `formalization.yaml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `ERK/Statement.lean:11–86` fixes the 18-reaction full ERK network and 17-reaction `k_on = 0` subnetwork, quantifying upper bounds over positive rates and positive stoichiometric compatibility classes and certifying Hurwitz stability of designated witness states via kernel-checked rational interval matrices (`decide`, not `native_decide`); the Feliu–Kaihnsa branch establishes separate spectral-crossing and reverse-step-deletion counterexamples.
- **`checks.strength`**: All `v1` documentary, tooling, and kernel-attribution catches are resolved at `d3ab7113` (PR #70 + PR #72) with independent verification: (1) `DERIVATION.md:252` now distinguishes the six positive roots of `P_7` (five corresponding to positive equilibria plus one non-physical positive root in `(3.69, 3.70)`, alongside one negative root, verified by exact-rational sign changes on `ERK/WitnessFull.lean:10–11`) and corrects the stale symbol `WitnessFull.roots` to `FullWitness.roots` (matching namespace `CatalysisHopfERK.ERK.FullWitness` at `ERK/WitnessFull.lean:5`); (2) `paper/main.tex:1117–1146` fixes the build target to `lake build Conjectures.CatalysisHopfERK.Main` (verified present), fixes `bash scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement ...`, updates all `Lean 4.34.1` strings to `v4.36.0` (0 hits remaining), and reconciles the 8 ERK vs 94 Feliu–Kaihnsa (`70 + 24` aliases) = 102 total mapping across `PAPERS.md:46`, `README.md`, and `DERIVATION.md`; and (3) `paper/main.tex` narrows the Lean-kernel attribution to the proved count bounds and designated Hurwitz-stable equilibria (three full-network and two `k_on = 0` stable states in `ERK/Statement.lean`), explicitly attributing the one-right-half-plane-eigenvalue count at each saddle to an external outward-rounded interval Routh computation and disclosing that external numerical scripts under `scripts/erk_steady_states` are not bundled in this repository.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: `HasSimpleHopfCrossing` certifies local spectral transversality only (limit-cycle existence requires invoking the classical Hopf bifurcation theorem); `netLV` certifies a purely imaginary eigenvalue pair only; the exact unstable-eigenvalue count at the two ERK saddles and numerical search workflows lie outside the 8 registered ERK Lean theorems.
- **`evidence`**: Primary references: Companion paper `Conjectures/CatalysisHopfERK/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106429`; `DERIVATION.md`; `README.md`). Diff `620b4b4b..d3ab7113` within the suite touches strictly `DERIVATION.md` and `paper/main.tex` (0 `.lean`, 0 `formalization.yaml` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria \
  CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10 CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Certificates \
  CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement \
  CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

### SA-Conjecture-FancherHorowitz-TUR-v2


```yaml
record_id: SA-Conjecture-FancherHorowitz-TUR-v2
audit_kind: catalog_entry
entry_id: Conjecture-FancherHorowitz-TUR
module: Conjectures/FancherHorowitz
watched_files:
  - Conjectures/FancherHorowitz/AdjointDualityC.lean
  - Conjectures/FancherHorowitz/BidirectedCycles.lean
  - Conjectures/FancherHorowitz/BinaryCutConjectureC.lean
  - Conjectures/FancherHorowitz/BipartiteCutC.lean
  - Conjectures/FancherHorowitz/CactusClosure.lean
  - Conjectures/FancherHorowitz/Defs.lean
  - Conjectures/FancherHorowitz/DetailedBalance.lean
  - Conjectures/FancherHorowitz/GeneralTheorems.lean
  - Conjectures/FancherHorowitz/GeneralizedTheta.lean
  - Conjectures/FancherHorowitz/Main.lean
  - Conjectures/FancherHorowitz/MultigraphLifting.lean
  - Conjectures/FancherHorowitz/N3Complete.lean
  - Conjectures/FancherHorowitz/N4Complete.lean
  - Conjectures/FancherHorowitz/OneSidedBinaryCutC.lean
  - Conjectures/FancherHorowitz/Q3Erratum.lean
  - Conjectures/FancherHorowitz/Q3ErratumLimit.lean
  - Conjectures/FancherHorowitz/RefutationAB.lean
  - Conjectures/FancherHorowitz/RefutationAB_N5.lean
  - Conjectures/FancherHorowitz/RefutationCompleteGraphs.lean
  - Conjectures/FancherHorowitz/SingleBranching.lean
  - Conjectures/FancherHorowitz/StrictSeparationN5.lean
  - Conjectures/FancherHorowitz/SubgraphClosure.lean
  - Conjectures/FancherHorowitz/ThetaK23Complete.lean
  - Conjectures/FancherHorowitz/TreewidthTwoComplete.lean
  - Conjectures/FancherHorowitz/DERIVATION.md
  - Conjectures/FancherHorowitz/README.md
  - Conjectures/FancherHorowitz/paper/figures/fig_binary_cut_k22.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_gn5_counterexample.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_hierarchy.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_q3_erratum.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_tw2_induction.tex
  - Conjectures/FancherHorowitz/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-FancherHorowitz-TUR-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 63
audited_declarations:
  - FancherHorowitz.adjObs_surjective_zeroSum
  - FancherHorowitz.balLaplacian_strictly_accretive
  - FancherHorowitz.conjectureC_iff_forall_adjObs_bound
  - FancherHorowitz.conjectureC_iff_forall_eq8
  - FancherHorowitz.globalW_potential_implies_adjObs_bound
  - FancherHorowitz.oneSidedBinaryCut_eq8_all_N
  - FancherHorowitz.conjectureA_bidirCycle
  - FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
  - FancherHorowitz.adjoint_edge_identity_all_N
  - FancherHorowitz.adjoint_trilinear_identity_all_N
  - FancherHorowitz.binaryCut_conjectureC_all_N
  - FancherHorowitz.kirchhoff_stationary_all_N
  - FancherHorowitz.bidirected_allCuts_N_le_five
  - FancherHorowitz.bidirected_twoComponent_binaryCut_all_N
  - FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.bipartite_minSideTwo_eq8_all_N
  - FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N
  - FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.conjectureADom_bidirCycle
  - FancherHorowitz.conjectureADom_wedge
  - FancherHorowitz.conjectures_cactus_spanning_subgraph
  - FancherHorowitz.conjectureADom_detailedBalance
  - FancherHorowitz.conjectureA_iff_conjectureB
  - FancherHorowitz.conjectureADom_generalizedTheta
  - FancherHorowitz.conjectures_K2k
  - FancherHorowitz.multiConjectures_K2k_all_multigraphs
  - FancherHorowitz.multiConjectureA_iff_multiConjectureB
  - FancherHorowitz.multiConjectures_at_most_four_states
  - FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
  - FancherHorowitz.conjectureADom_K4
  - FancherHorowitz.conjectures_four_state_of_strongly_connected
  - FancherHorowitz.sharp_dimension_threshold_AB
  - FancherHorowitz.multi_adjoint_trilinear_gap_all_N
  - FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.not_gcs_K22_all_families
  - FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.singletonCut_conjectureC_all_N
  - FancherHorowitz.q3_erratum_refutation
  - FancherHorowitz.q3_finite_rate_refutes_three_quarters
  - FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
  - FancherHorowitz.L_n5_separation_gap
  - FancherHorowitz.not_conjectureA_G_n5
  - FancherHorowitz.not_conjectureB_G_n5
  - FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
  - FancherHorowitz.conjectureADom_singleBranching
  - FancherHorowitz.multiConjectures_bicyclic
  - FancherHorowitz.multiConjectures_singleBranching_all_multigraphs
  - FancherHorowitz.pl_first_hit_prob
  - FancherHorowitz.conjectureC_G_n5
  - FancherHorowitz.conjectureC_prime_G_n5
  - FancherHorowitz.strict_separation_AB_vs_C
  - FancherHorowitz.conjectureA_of_spanning_supergraph
  - FancherHorowitz.conjectureADom_K23
  - FancherHorowitz.conjectureADom_Theta123
  - FancherHorowitz.G_n5_hasK4Minor
  - FancherHorowitz.P_mat_balFlux
  - FancherHorowitz.balancedFlux_conjectureADom_noK4Minor
  - FancherHorowitz.conjectureADom_noK4Minor
  - FancherHorowitz.multiConjectures_noK4Minor
  - FancherHorowitz.noK4Minor_exists_deg_le_two
  - FancherHorowitz.noK4Minor_of_contract
  - FancherHorowitz.noK4Minor_of_subgraph
  - FancherHorowitz.sharp_minor_threshold_AB
```

- **`checks.symbol`**: All 63 registered FQNs across the 24 `Conjectures/FancherHorowitz/*.lean` modules (224 public theorems + 775 private theorems in total across 20,052 lines, of which 63 core headline declarations are registered) resolve uniquely with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All 24 Lean files, this entry's block in `formalization.yaml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: finite spanning-tree sums over loopless directed (multi)graphs; `q3_finite_rate_sensitivity_approx_quarter` (`Q3ErratumLimit.lean:309–313`) takes arbitrary positive tolerances `δ, ε₀` and exhibits strictly positive finite rates on `Q_3` within `δ` of `1/4` (alongside `q3_finite_rate_refutes_three_quarters` at line 345 strictly refuting the `3/4` lower bound at positive finite rates).
- **`checks.strength`**: All `v1` documentary, external-computation, and inventory catches are resolved at `d3ab7113` (PR #70 + PR #72) with independent verification: (1) `DERIVATION.md:17, 282`, `README.md:55–56`, and `paper/main.tex:143, 666` now distinguish exact limit covariance from arbitrary finite-rate approximation (`|obsResponse - 1/4| < δ`), citing `q3_finite_rate_sensitivity_approx_quarter` alongside `q3_finite_rate_refutes_three_quarters`; (2) the abstract and body of `paper/main.tex` stratify the `N ≤ 5` SI Theorem 1 census and the `384²` endpoint enumeration explicitly as external exact-arithmetic computations (not checked in the Lean 4 kernel), separating them from the Lean-proved refutation of `3/4`; (3) `paper/main.tex:728, 737` reconciles the `224` public Lean theorems across 24 files with the `63` registered headline declarations in `formalization.yaml`, renames stale `FancherHorowitz.lean` to `Main.lean` (verified present), and updates `Lean v4.34.1`/`Mathlib v4.34.1` to `v4.36.0`; and (4) `paper/main.tex` aligns all suite line counts to the measured `20,052` lines across 24 files (`N4Complete` 1,099, `BidirectedCycles` 1,428, `ThetaK23Complete` 1,414, `BipartiteCutC` 1,855, `Q3ErratumLimit` 356) and updates Code Availability to separate the distributed Lean suite from the external, non-distributed `verify_fraction.py` / `tensor_census.py` replay scripts.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: Lean formalizes the finite spanning-tree response ratio (identifying it with `∂_λ ln π_r` is an unformalized modeling bridge); the `N ≤ 5` SI Theorem 1 census and the `384²` lower-bound enumeration are external exact-arithmetic results requiring external scripts for independent replay; general fixed-`(W, d)` Conjecture C for `N ≥ 5` and SI Theorem 1 for `N ≥ 6` remain open.
- **`evidence`**: Primary references: Companion paper `Conjectures/FancherHorowitz/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106436`; `DERIVATION.md`; `README.md`). Diff `620b4b4b..d3ab7113` within the suite touches strictly `DERIVATION.md`, `README.md`, and `paper/main.tex` (0 `.lean`, 0 `formalization.yaml` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.AdjointDualityC \
  FancherHorowitz.adjObs_surjective_zeroSum FancherHorowitz.balLaplacian_strictly_accretive FancherHorowitz.conjectureC_iff_forall_adjObs_bound \
  FancherHorowitz.conjectureC_iff_forall_eq8 FancherHorowitz.globalW_potential_implies_adjObs_bound FancherHorowitz.oneSidedBinaryCut_eq8_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BidirectedCycles FancherHorowitz.conjectureA_bidirCycle FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BinaryCutConjectureC FancherHorowitz.adjoint_edge_identity_all_N FancherHorowitz.adjoint_trilinear_identity_all_N FancherHorowitz.binaryCut_conjectureC_all_N FancherHorowitz.kirchhoff_stationary_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BipartiteCutC \
  FancherHorowitz.bidirected_allCuts_N_le_five FancherHorowitz.bidirected_twoComponent_binaryCut_all_N FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N \
  FancherHorowitz.bipartite_minSideTwo_eq8_all_N FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.CactusClosure FancherHorowitz.conjectureADom_bidirCycle FancherHorowitz.conjectureADom_wedge FancherHorowitz.conjectures_cactus_spanning_subgraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.DetailedBalance FancherHorowitz.conjectureADom_detailedBalance
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralTheorems FancherHorowitz.conjectureA_iff_conjectureB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralizedTheta FancherHorowitz.conjectureADom_generalizedTheta FancherHorowitz.conjectures_K2k FancherHorowitz.multiConjectures_K2k_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.MultigraphLifting FancherHorowitz.multiConjectureA_iff_multiConjectureB FancherHorowitz.multiConjectures_at_most_four_states FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.N4Complete FancherHorowitz.conjectureADom_K4 FancherHorowitz.conjectures_four_state_of_strongly_connected FancherHorowitz.sharp_dimension_threshold_AB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.OneSidedBinaryCutC \
  FancherHorowitz.multi_adjoint_trilinear_gap_all_N FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.not_gcs_K22_all_families \
  FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.singletonCut_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3Erratum FancherHorowitz.q3_erratum_refutation
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3ErratumLimit FancherHorowitz.q3_finite_rate_refutes_three_quarters FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationAB_N5 FancherHorowitz.L_n5_separation_gap FancherHorowitz.not_conjectureA_G_n5 FancherHorowitz.not_conjectureB_G_n5
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationCompleteGraphs FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SingleBranching FancherHorowitz.conjectureADom_singleBranching FancherHorowitz.multiConjectures_bicyclic FancherHorowitz.multiConjectures_singleBranching_all_multigraphs FancherHorowitz.pl_first_hit_prob
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.StrictSeparationN5 FancherHorowitz.conjectureC_G_n5 FancherHorowitz.conjectureC_prime_G_n5 FancherHorowitz.strict_separation_AB_vs_C
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SubgraphClosure FancherHorowitz.conjectureA_of_spanning_supergraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.ThetaK23Complete FancherHorowitz.conjectureADom_K23 FancherHorowitz.conjectureADom_Theta123
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.TreewidthTwoComplete \
  FancherHorowitz.G_n5_hasK4Minor FancherHorowitz.P_mat_balFlux FancherHorowitz.balancedFlux_conjectureADom_noK4Minor \
  FancherHorowitz.conjectureADom_noK4Minor FancherHorowitz.multiConjectures_noK4Minor FancherHorowitz.noK4Minor_exists_deg_le_two \
  FancherHorowitz.noK4Minor_of_contract FancherHorowitz.noK4Minor_of_subgraph FancherHorowitz.sharp_minor_threshold_AB
```

### SA-Conjecture-Mohar-MedianEigenvalues-v2


```yaml
record_id: SA-Conjecture-Mohar-MedianEigenvalues-v2
audit_kind: catalog_entry
entry_id: Conjecture-Mohar-MedianEigenvalues
module: Conjectures/Mohar
watched_files:
  - Conjectures/Mohar/D4/CertificateBounds.lean
  - Conjectures/Mohar/D4/GraphMoments.lean
  - Conjectures/Mohar/D4/Integrality.lean
  - Conjectures/Mohar/D4/IntervalBounds.lean
  - Conjectures/Mohar/D4/Main.lean
  - Conjectures/Mohar/D4/Polynomials.lean
  - Conjectures/Mohar/Extensions/Conjecture62Extensions.lean
  - Conjectures/Mohar/Extensions/Conjecture62Girth.lean
  - Conjectures/Mohar/Extensions/Conjecture64Connected.lean
  - Conjectures/Mohar/Extensions/Conjecture64Disproof.lean
  - Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean
  - Conjectures/Mohar/General/GraphMoments.lean
  - Conjectures/Mohar/General/Integrality.lean
  - Conjectures/Mohar/General/LargeD.lean
  - Conjectures/Mohar/General/MoharAllD.lean
  - Conjectures/Mohar/General/MoharTheorem.lean
  - Conjectures/Mohar/General/Pilot6.lean
  - Conjectures/Mohar/General/Pilot7.lean
  - Conjectures/Mohar/General/ReflectiveArithmetic.lean
  - Conjectures/Mohar/General/ReflectiveChecker.lean
  - Conjectures/Mohar/General/ReflectivePolynomials.lean
  - Conjectures/Mohar/General/SmallDegrees/D11.lean
  - Conjectures/Mohar/General/SmallDegrees/D12.lean
  - Conjectures/Mohar/General/SmallDegrees/D13.lean
  - Conjectures/Mohar/General/SmallDegrees/D14.lean
  - Conjectures/Mohar/General/SmallDegrees/D15.lean
  - Conjectures/Mohar/General/SmallDegrees/D16.lean
  - Conjectures/Mohar/General/SmallDegrees/D18.lean
  - Conjectures/Mohar/General/SmallDegrees/D19.lean
  - Conjectures/Mohar/General/SmallDegrees/D20.lean
  - Conjectures/Mohar/General/SmallDegrees/D21.lean
  - Conjectures/Mohar/General/SmallDegrees/D22.lean
  - Conjectures/Mohar/General/SmallDegrees/D23.lean
  - Conjectures/Mohar/General/SmallDegrees/D24.lean
  - Conjectures/Mohar/General/SmallDegrees/D25.lean
  - Conjectures/Mohar/General/SmallDegrees/D27.lean
  - Conjectures/Mohar/General/SmallDegrees/D28.lean
  - Conjectures/Mohar/General/SmallDegrees/D29.lean
  - Conjectures/Mohar/General/SmallDegrees/D3.lean
  - Conjectures/Mohar/General/SmallDegrees/D30.lean
  - Conjectures/Mohar/General/SmallDegrees/D31.lean
  - Conjectures/Mohar/General/SmallDegrees/D32.lean
  - Conjectures/Mohar/General/SmallDegrees/D33.lean
  - Conjectures/Mohar/General/SmallDegrees/D34.lean
  - Conjectures/Mohar/General/SmallDegrees/D35.lean
  - Conjectures/Mohar/General/SmallDegrees/D36.lean
  - Conjectures/Mohar/General/SmallDegrees/D38.lean
  - Conjectures/Mohar/General/SmallDegrees/D39.lean
  - Conjectures/Mohar/General/SmallDegrees/D8.lean
  - Conjectures/Mohar/General/SmallDegrees/D9.lean
  - Conjectures/Mohar/General/SmallDegreesAll.lean
  - Conjectures/Mohar/General/UpperAndSquare.lean
  - Conjectures/Mohar/DERIVATION.md
  - Conjectures/Mohar/README.md
  - Conjectures/Mohar/README.zh-CN.md
  - Conjectures/Mohar/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-Mohar-MedianEigenvalues-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 64
audited_declarations:
  - MoharD4.mohar_d4_neg_tail_lt_general
  - MoharD4.mohar_d4_neg_tail_lt
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
  - MoharGeneral.mohar_neg_tail_lt
  - MoharGeneral.mohar_lower_bound
  - MoharGeneral.mohar_median_bounds
  - MoharGeneral.mohar_median_abs_bounds
  - MoharGeneral.mohar_median_abs_bounds_fin
  - MoharGeneral.mohar_median_abs_bounds_ge_two
  - MoharGeneral.mohar_median_abs_bounds_ge_two_fin
  - MoharExtensions.petersenRook_degree_sum
  - MoharExtensions.petersenRook_average_degree
  - MoharExtensions.petersenRook_average_degree_range
  - MoharExtensions.petersenRookVector_eigen
  - MoharExtensions.petersenRookVector_independent
  - MoharExtensions.petersenRook_card_eigenvalues_le_neg_two
  - MoharExtensions.petersenRook_lower_median_le_neg_two
  - MoharExtensions.conjecture64_disproved
  - MoharExtensions.not_conjecture64
  - MoharExtensions.connectedWitness_connected
  - MoharExtensions.connectedWitness_degree_sum
  - MoharExtensions.connectedWitness_average_degree
  - MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_eq_neg_two
  - MoharExtensions.conjecture64_connected_disproved
  - MoharExtensions.not_conjecture64_connected
  - MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces
  - MoharExtensions.girth7_adjacency_moments
  - MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths
  - MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two
  - MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
  - MoharExtensions.card_eigenvalue_tail_add_finrank_le
  - MoharExtensions.card_eigenvalue_tail_le_compl
  - MoharExtensions.median_abs_le_of_principal_form
  - MoharExtensions.lower_median_of_principal_form
  - MoharExtensions.lower_median_ge_neg_one_of_induced_cliques
  - MoharExtensions.median_abs_le_of_weighted_adjacency
  - MoharExtensions.median_abs_le_sqrt_two_of_induced_paths
  - MoharExtensions.block_tail_le_of_one_vector
  - MoharExtensions.median_abs_le_of_independent_part_vector
  - MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference
  - MoharExtensions.cubic_adjacency_tail_counts
  - MoharExtensions.edgeIncidence_mul_transpose
  - MoharExtensions.edgeIncidence_transpose_mul
  - MoharExtensions.lineGraph_median_abs_le_seven_fifths
  - MoharExtensions.squareFree_regular_fourth_diag
  - MoharExtensions.cubic_squareFree_fourth_trace
  - MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths
  - MoharExtensions.projectivePlanePolynomial_diagonal_zero
  - MoharExtensions.projectivePlanePolynomial_indefinite
  - MoharExtensions.degreeEight_moment_matching_tail_obstruction
  - MoharExtensions.no_degreeEight_tail_majorant
  - MoharGeneral.bruck_ryser_order_six
  - MoharGeneral.not_hasProjectivePlane_six
  - MoharGeneral.projectivePlane_spectral_defect
  - MoharGeneral.mohar_non_pp_upper_gap
  - MoharGeneral.mohar_non_pp_triangle_free_lower_gap
  - MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap
  - MoharGeneral.mohar_d7_upper_gap
  - MoharGeneral.mohar_d7_triangle_free_lower_gap
  - MoharGeneral.mohar_d11_upper_gap
  - MoharGeneral.mohar_d11_triangle_free_lower_gap
```

- **`checks.symbol`**: All 64 registered FQNs across the 8 registered modules (by directory: `General` 7, `Extensions` 53, `D4` 4; by FQN namespace: `MoharGeneral` 17 because `Extensions/NonProjectivePlaneGaps.lean` opens `namespace MoharGeneral` for its 10 declarations, `MoharExtensions` 43, `MoharD4` 4) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` (reflective finite-degree certificates use kernel-checked `decide +kernel`). All 52 watched Lean files, this entry's block in `formalization.yaml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: finite nonempty simple undirected graphs with decidable adjacency and pointwise `degree v ≤ d`; disconnected Conjecture 6.4 disproof (`Extensions/Conjecture64Disproof.lean:147, 181`) proves `≤ -2`, whereas the connected witness (`Extensions/Conjecture64Connected.lean:268, 276`) proves `= -2`; the degree-`≤ 8` no-go consumes the stored normalized rational trace tuple `degreeEightMoment` (`Extensions/Conjecture62Extensions.lean:941–942`).
- **`checks.strength`**: All `v1` attribution, tooling, and tail-mass scope catches are resolved at `d3ab7113` (PR #70 + PR #72) with independent source verification: (1) `paper/main.tex:118` and `DERIVATION.md` now separate the Lean-proved inequality `λ_ℓ(G_0) ≤ -2` (`petersenRook_lower_median_le_neg_two`, which suffices for the disproof) from the analytic equality `λ_ℓ(G_0) = -2`; (2) `paper/main.tex:168, 781–795` explicitly marks the 78-vertex girth-6 4-regular graph-to-traces calculation as external and recorded as the stored tuple `degreeEightMoment` in `Conjecture62Extensions.lean`, while narrowing the Lean-verified claim to strict tail masses exceeding `1/2` (matching `degreeEight_moment_matching_tail_obstruction` at line 986 via `decide +kernel`) and attributing the sharper `≈ 50.96%` / `≈ 51.01%` percentages (`W_+ ≈ 0.509637`, `W_- ≈ 0.510084`, independently checked by exact-rational summation) to external rational evaluation of the witness weights; and (3) `paper/main.tex:64, 823` reconciles the `7 / 53 / 4` directory split with the `17 / 43 / 4` namespace split (`NonProjectivePlaneGaps.lean:12` confirmed in `MoharGeneral`) and replaces absent `verify_mohar.sh`/`verify_extensions.sh` with `lake build Conjectures`, `bash scripts/verify_axioms.sh --profile standard_only ...`, and `python3 -B scripts/check_repo.py`. The lone historical provenance mention of `v4.34.1` (`main.tex:808`) explicitly notes porting to current `v4.36.0` with zero statement changes.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: the degree-`≤ 8` no-go applies to polynomial majorants on the specified moment tuple and does not settle general Conjecture 6.2 (`√2`); positive Conjecture 6.4 regimes, sixth-moment weighted defect, and the `n ≤ 12` census lie outside the 64 registered Lean declarations.
- **`evidence`**: Primary references: Companion paper `Conjectures/Mohar/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106438`; `DERIVATION.md`; `README.md`). Diff `620b4b4b..d3ab7113` within the suite touches strictly `DERIVATION.md` and `paper/main.tex` (0 `.lean`, 0 `formalization.yaml` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.D4.Main MoharD4.mohar_d4_neg_tail_lt_general MoharD4.mohar_d4_neg_tail_lt MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharTheorem \
  MoharGeneral.mohar_neg_tail_lt MoharGeneral.mohar_lower_bound MoharGeneral.mohar_median_bounds \
  MoharGeneral.mohar_median_abs_bounds MoharGeneral.mohar_median_abs_bounds_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharAllD MoharGeneral.mohar_median_abs_bounds_ge_two MoharGeneral.mohar_median_abs_bounds_ge_two_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Disproof \
  MoharExtensions.petersenRook_degree_sum MoharExtensions.petersenRook_average_degree MoharExtensions.petersenRook_average_degree_range \
  MoharExtensions.petersenRookVector_eigen MoharExtensions.petersenRookVector_independent MoharExtensions.petersenRook_card_eigenvalues_le_neg_two \
  MoharExtensions.petersenRook_lower_median_le_neg_two MoharExtensions.conjecture64_disproved MoharExtensions.not_conjecture64
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Connected \
  MoharExtensions.connectedWitness_connected MoharExtensions.connectedWitness_degree_sum MoharExtensions.connectedWitness_average_degree \
  MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two MoharExtensions.connectedWitness_lower_median_le_neg_two MoharExtensions.connectedWitness_lower_median_eq_neg_two \
  MoharExtensions.conjecture64_connected_disproved MoharExtensions.not_conjecture64_connected
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Girth \
  MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces MoharExtensions.girth7_adjacency_moments MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths \
  MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Extensions \
  MoharExtensions.card_eigenvalue_tail_add_finrank_le MoharExtensions.card_eigenvalue_tail_le_compl MoharExtensions.median_abs_le_of_principal_form \
  MoharExtensions.lower_median_of_principal_form MoharExtensions.lower_median_ge_neg_one_of_induced_cliques MoharExtensions.median_abs_le_of_weighted_adjacency \
  MoharExtensions.median_abs_le_sqrt_two_of_induced_paths MoharExtensions.block_tail_le_of_one_vector MoharExtensions.median_abs_le_of_independent_part_vector \
  MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference MoharExtensions.cubic_adjacency_tail_counts MoharExtensions.edgeIncidence_mul_transpose \
  MoharExtensions.edgeIncidence_transpose_mul MoharExtensions.lineGraph_median_abs_le_seven_fifths MoharExtensions.squareFree_regular_fourth_diag \
  MoharExtensions.cubic_squareFree_fourth_trace MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths MoharExtensions.projectivePlanePolynomial_diagonal_zero \
  MoharExtensions.projectivePlanePolynomial_indefinite MoharExtensions.degreeEight_moment_matching_tail_obstruction MoharExtensions.no_degreeEight_tail_majorant
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.NonProjectivePlaneGaps \
  MoharGeneral.bruck_ryser_order_six MoharGeneral.not_hasProjectivePlane_six MoharGeneral.projectivePlane_spectral_defect \
  MoharGeneral.mohar_non_pp_upper_gap MoharGeneral.mohar_non_pp_triangle_free_lower_gap MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap \
  MoharGeneral.mohar_d7_upper_gap MoharGeneral.mohar_d7_triangle_free_lower_gap MoharGeneral.mohar_d11_upper_gap \
  MoharGeneral.mohar_d11_triangle_free_lower_gap
```

### SA-Conjecture-UniversalIonization-v2


```yaml
record_id: SA-Conjecture-UniversalIonization-v2
audit_kind: catalog_entry
entry_id: Conjecture-UniversalIonization
module: Conjectures/UniversalIonization
watched_files:
  - Conjectures/UniversalIonization/IntervalArith.lean
  - Conjectures/UniversalIonization/SecantConcavity.lean
  - Conjectures/UniversalIonization/CosineSOSCore.lean
  - Conjectures/UniversalIonization/CertC1.lean
  - Conjectures/UniversalIonization/CertC2.lean
  - Conjectures/UniversalIonization/CertC3.lean
  - Conjectures/UniversalIonization/HPSAlgebraS3.lean
  - Conjectures/UniversalIonization/HPSAlgebraOther.lean
  - Conjectures/UniversalIonization/MainTheorems.lean
  - Conjectures/UniversalIonization/DERIVATION.md
  - Conjectures/UniversalIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-UniversalIonization-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 62
audited_declarations:
  - Conjectures.UniversalIonization.IntervalArith.fdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.cdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.expFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.cosFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty
  - Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
  - Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound
  - Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound
  - Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
  - Conjectures.UniversalIonization.CertC1.check_C1_s3_m1
  - Conjectures.UniversalIonization.CertC1.cert_c1_nonneg
  - Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
  - Conjectures.UniversalIonization.CertC2.check_C2_s3_m6
  - Conjectures.UniversalIonization.CertC2.cert_c2_nonneg
  - Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
  - Conjectures.UniversalIonization.CertC3.check_C3_s2_m4
  - Conjectures.UniversalIonization.CertC3.cert_c3_nonneg
  - Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
  - Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt
  - Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
  - Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt
  - Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4
  - Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

- **`checks.symbol`**: All 62 registered FQNs across the 9 suite modules (`IntervalArith`, `SecantConcavity`, `CosineSOSCore`, `CertC1`, `CertC2`, `CertC3`, `HPSAlgebraS3`, `HPSAlgebraOther`, `MainTheorems`) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Every suite-local Lean, TeX, and Markdown file, the `formalization.yaml` entry block, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `9708f572` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `checkLeaves_sound` requires the explicit tail budget beyond `[0, 3]`; atomic ionization bounds consume the named interface records (`HPSAtomInputS3`, `HPSAtomInputS2`, `BGBBosonInputS2`, `HartreeInputS2`) with `β_rad ≤ β`, mean-field/kinetic/BGB/Lieb hypotheses, and explicit `Z`-cutoffs, paired with nonemptiness witnesses (`fermion_s3_interface_nonempty`, `fermion_s2_interface_nonempty`, `boson_s2_interface_nonempty`).
- **`checks.strength`**: Unchanged from `v1`: unconditional kernel-checked cosine sum-of-squares radial certificates (`C1`, `C2`, `C3` via `decide +kernel`) paired with conditional non-asymptotic ionization bounds (`*_allN` handles `N ≤ 1` directly and retains the interface for `N ≥ 2`). `SA-Conjecture-UniversalIonization-v1` derived `stale` at `d3ab7113` solely because global `PAPERS.md` was regenerated by unrelated catalog additions; the suite's own row (`PAPERS.md:38`: 62 declarations, `QuantumChemistry`, conditional non-asymptotic ionization bounds) was independently confirmed accurate and unchanged, and global `PAPERS.md` is removed from `watched_files` under the standing suite-local watch policy (with `DERIVATION.md` included alongside `paper/main.tex`).
- **`boundaries`**: Disclosed conditional reduction carries forward from `v1`: ionization theorems quantify over abstract real tuples satisfying the HPS/BGB/Hartree interfaces rather than formalizing the `N`-electron Schrödinger operator or physical `N_c(Z)`; interface witnesses certify algebraic satisfiability only; irrationality of `β_rad` and strict comparison against every literature constant lie outside registered Lean declarations.
- **`evidence`**: Primary references: Companion paper `Conjectures/UniversalIonization/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106392`, `tab:modules`, `def:radialdomain`, `rem:assumptions`; `DERIVATION.md`). Diff `9708f572..d3ab7113` across all 13 `v2` watched files and the `formalization.yaml` entry block is empty. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.IntervalArith \
  Conjectures.UniversalIonization.IntervalArith.fdiv_sound Conjectures.UniversalIonization.IntervalArith.cdiv_sound Conjectures.UniversalIonization.IntervalArith.expFixed_sound \
  Conjectures.UniversalIonization.IntervalArith.cosFixed_sound Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.SecantConcavity Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CosineSOSCore \
  Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3 Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3 \
  Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2 \
  Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3 Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC1 Conjectures.UniversalIonization.CertC1.check_C1_s3_m1 Conjectures.UniversalIonization.CertC1.cert_c1_nonneg Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC2 Conjectures.UniversalIonization.CertC2.check_C2_s3_m6 Conjectures.UniversalIonization.CertC2.cert_c2_nonneg Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC3 Conjectures.UniversalIonization.CertC3.check_C3_s2_m4 Conjectures.UniversalIonization.CertC3.cert_c3_nonneg Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraS3 \
  Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2 \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraOther \
  Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness \
  Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10 Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.MainTheorems \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2 \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2 Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10 \
  Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12 Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4 Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty \
  Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

### SA-Conjecture-ElectrocatalysisGlobalLimits-v2


```yaml
record_id: SA-Conjecture-ElectrocatalysisGlobalLimits-v2
audit_kind: catalog_entry
entry_id: Conjecture-ElectrocatalysisGlobalLimits
module: Conjectures/ElectrocatalysisGlobalLimits
watched_files:
  - Conjectures/ElectrocatalysisGlobalLimits/Statement.lean
  - Conjectures/ElectrocatalysisGlobalLimits/Core.lean
  - Conjectures/ElectrocatalysisGlobalLimits/CompatOER.lean
  - Conjectures/ElectrocatalysisGlobalLimits/SabatierLSR.lean
  - Conjectures/ElectrocatalysisGlobalLimits/TafelNoGo.lean
  - Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean
  - Papers/ElectrocatalysisHER_OER/Defs.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - Conjectures/ElectrocatalysisGlobalLimits/DERIVATION.md
  - Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_intro.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_framework.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite3.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_implications.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_conclusion.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig3.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-ElectrocatalysisGlobalLimits-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 51
audited_declarations:
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

- **`checks.symbol`**: All 51 registered wrapper FQNs in `Statement.lean` (matching `appendix.tex` #1–#51 and their underlying proofs across `Core`, `CompatOER`, `SabatierLSR`, `TafelNoGo`, and `NonlinearCO2RR`) resolve uniquely to public theorems with zero executable `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` (the single raw word `axiom` occurs inside a module doc comment at `Statement.lean:13`). All 23 `v2` watched files (suite Lean/TeX/Markdown sources, `Papers/ElectrocatalysisHER_OER/Defs.lean`, `ChemPaperLib/Electrochemistry/ButlerVolmer.lean`, `lake-manifest.json`, `lean-toolchain`) and the `formalization.yaml` entry block are byte-identical between `9708f572` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `UnicyclicECatParams` and `CO2RRHERRates` positivity premises, four-step unicyclic OER LSR parameters (`Statement.lean:132–186`), overpotential/cycle/sign hypotheses for strict log-concavity and monotone Tafel slope (`Statement.lean:258–279`), and fixed CO₂RR/HER rate data (`Statement.lean:325–352`).
- **`checks.strength`**: Unchanged from `v1`: exact Sabatier ceilings, OER LSR crossover and `α = 1/2` flux-ratio upper-bound limit `2 exp(-βδ/4)`, strict log-flux concavity and monotone Tafel slope for unicyclic mechanisms, parallel two-cycle positive-curvature witness, and unique positive CO₂RR/HER steady state with strict selectivity upper bounds and an `ε`-tight family. `SA-Conjecture-ElectrocatalysisGlobalLimits-v1` derived `stale` at `d3ab7113` solely because global `PAPERS.md` was regenerated by unrelated catalog additions; the suite's row (`PAPERS.md:39`: 51 theorems, `Electrochemistry`, plus explicit `appendix.tex` link at line 52) was independently verified accurate, and global `PAPERS.md` is dropped from `watched_files` while expanding local coverage to `DERIVATION.md` and all suite `.tex` files.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: frozen mass-action and Butler–Volmer kinetic models without transport or double-layer effects; `thm3a_co2rr_unique_positive_steady_state` proves steady-state uniqueness without dynamical global convergence; `thm3b_co2rr_selectivity_eps_tight` proves `ε`-tightness rather than finite-parameter attainment.
- **`evidence`**: Primary references: Companion paper `Conjectures/ElectrocatalysisGlobalLimits/paper/` (`main.tex`, `appendix.tex`, `sec_intro.tex`, `sec_framework.tex`, `sec_suite1–3.tex`, `sec_implications.tex`, `sec_conclusion.tex`, `figs/fig1–3.tex`; `DERIVATION.md`; Zenodo DOI `10.5281/zenodo.25106397`). Diff `9708f572..d3ab7113` across all 23 `v2` watched files and the `formalization.yaml` entry block is empty. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.ElectrocatalysisGlobalLimits.Statement \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1 Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

### SA-Conjecture-LowerEndotacticPersistence-v2


```yaml
record_id: SA-Conjecture-LowerEndotacticPersistence-v2
audit_kind: catalog_entry
entry_id: Conjecture-LowerEndotacticPersistence
module: Conjectures/LowerEndotacticPersistence
watched_files:
  - Conjectures/LowerEndotacticPersistence/Defs.lean
  - Conjectures/LowerEndotacticPersistence/LowerEndotactic.lean
  - Conjectures/LowerEndotacticPersistence/CaratheodoryMono.lean
  - Conjectures/LowerEndotacticPersistence/Main.lean
  - Conjectures/LowerEndotacticPersistence/OneSidedBarrier.lean
  - Conjectures/LowerEndotacticPersistence/GMASRegime2A.lean
  - Conjectures/LowerEndotacticPersistence/Examples/BlowUp3D.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean
  - Conjectures/LowerEndotacticPersistence/DERIVATION.md
  - Conjectures/LowerEndotacticPersistence/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-LowerEndotacticPersistence-v1
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 14
audited_declarations:
  - LowerEndotacticPersistence.isLowerEndotactic_iff_witness
  - LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
  - LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
  - LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
  - LowerEndotacticPersistence.blowup3D_isLowerEndotactic
  - LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic
  - LowerEndotacticPersistence.blowup3D_not_weaklyReversible
  - LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed
  - LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
  - LowerEndotacticPersistence.gmas_regime2A_linkage_persistence
  - LowerEndotacticPersistence.gmas_regime2A_global_persistence
  - LowerEndotacticPersistence.gmas_regime2A_3D_example
```

- **`checks.symbol`**: All 14 registered FQNs across `LowerEndotactic`, `CaratheodoryMono`, `Main`, `Examples/BlowUp3D`, and `GMASRegime2A` resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All 12 `v2` watched files (7 suite Lean files, vendored `vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean`, `DERIVATION.md`, `paper/main.tex`, `lake-manifest.json`, `lean-toolchain`) and the `formalization.yaml` entry block are byte-identical between `9708f572` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `Main.lean:7–23` quantifies over arbitrary positive dimension `d > 0`, lower-endotactic real-complex networks, positive bounded rate intervals, uniform upper bound `M`, and initial floor `δ₀`, with uniform persistence constant `ε` chosen strictly before `(κ, x₀, x)`; `Main.lean:58–66` explicitly states global forward existence, positivity, and uniform boundedness for integer-complex networks.
- **`checks.strength`**: Unchanged from `v1` (`verified_faithful` by both independent reviewers): quantifier order, 3D blow-up dichotomy (5 theorems in `Examples/BlowUp3D.lean`), and GMAS Regime 2A persistence (3 theorems in `GMASRegime2A.lean`) match `paper/main.tex` and `PAPERS.md:40` (14 `Kinetics` declarations, bounded positive trajectories) faithfully. `SA-Conjecture-LowerEndotacticPersistence-v1` derived `stale` at `d3ab7113` solely because global `PAPERS.md` was regenerated by unrelated catalog additions; global `PAPERS.md` is dropped from `watched_files` and `DERIVATION.md` is included under the standing suite-local watch policy.
- **`boundaries`**: Positivity, global forward existence, and the a-priori trajectory bound `M` are explicit inputs (justified by the 3D blow-up obstruction `blowup3D_no_global_positive_solution_from_blowup_seed` at `Examples/BlowUp3D.lean:138`, paired with the bounded persistent witness at line 195); GMAS Regime 2A (`GMASRegime2A.lean:266, 294`) is an explicitly scoped linkage-class/kinetic-order subclass.
- **`evidence`**: Primary references: Companion paper `Conjectures/LowerEndotacticPersistence/paper/main.tex` (`tab:correspondence`, `thm:main`, `rem:quantifiers`, `thm:3dblowup`, `thm:gmas`; `DERIVATION.md`; Zenodo DOI `10.5281/zenodo.25106402`). Diff `9708f572..d3ab7113` across all 12 `v2` watched files and the `formalization.yaml` entry block is empty. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.LowerEndotactic LowerEndotacticPersistence.isLowerEndotactic_iff_witness LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.CaratheodoryMono LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Main LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D \
  LowerEndotacticPersistence.blowup3D_isLowerEndotactic LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic LowerEndotacticPersistence.blowup3D_not_weaklyReversible \
  LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.GMASRegime2A LowerEndotacticPersistence.gmas_regime2A_linkage_persistence LowerEndotacticPersistence.gmas_regime2A_global_persistence LowerEndotacticPersistence.gmas_regime2A_3D_example
```

### SA-Conjecture-PerdewSun-ExactExchangeBound-v2


```yaml
record_id: SA-Conjecture-PerdewSun-ExactExchangeBound-v2
audit_kind: catalog_entry
entry_id: Conjecture-PerdewSun-ExactExchangeBound
module: Conjectures/PerdewSunFx
watched_files:
  - Conjectures/PerdewSunFx/Core/BallFourier.lean
  - Conjectures/PerdewSunFx/Core/BoxWindows.lean
  - Conjectures/PerdewSunFx/Core/CertChecks0.lean
  - Conjectures/PerdewSunFx/Core/CertChecks1.lean
  - Conjectures/PerdewSunFx/Core/CertChecks2.lean
  - Conjectures/PerdewSunFx/Core/CertChecks3.lean
  - Conjectures/PerdewSunFx/Core/CertData.lean
  - Conjectures/PerdewSunFx/Core/CertReflect.lean
  - Conjectures/PerdewSunFx/Core/Certificate.lean
  - Conjectures/PerdewSunFx/Core/Cover.lean
  - Conjectures/PerdewSunFx/Core/CoverRadial.lean
  - Conjectures/PerdewSunFx/Core/ExchangeEnvelope.lean
  - Conjectures/PerdewSunFx/Core/RadialKnots.lean
  - Conjectures/PerdewSunFx/Core/RaySoundness.lean
  - Conjectures/PerdewSunFx/Core/ScaleLocalizedBochner.lean
  - Conjectures/PerdewSunFx/Core/SincSlater.lean
  - Conjectures/PerdewSunFx/Core/SincTaylor.lean
  - Conjectures/PerdewSunFx/Core/SinePolynomial.lean
  - Conjectures/PerdewSunFx/Core/SineSoundness.lean
  - Conjectures/PerdewSunFx/Core/SlaterExchange.lean
  - Conjectures/PerdewSunFx/Core/SlaterSpectral.lean
  - Conjectures/PerdewSunFx/Core/StepWindows.lean
  - Conjectures/PerdewSunFx/Main.lean
  - Conjectures/PerdewSunFx/N2/AngularConstants.lean
  - Conjectures/PerdewSunFx/N2/BallRadialPartition.lean
  - Conjectures/PerdewSunFx/N2/BinaryShell.lean
  - Conjectures/PerdewSunFx/N2/ConvexSlack.lean
  - Conjectures/PerdewSunFx/N2/DipoleEstimate.lean
  - Conjectures/PerdewSunFx/N2/LogKernel.lean
  - Conjectures/PerdewSunFx/N2/LogKernelLp.lean
  - Conjectures/PerdewSunFx/N2/LogMoments.lean
  - Conjectures/PerdewSunFx/N2/Median.lean
  - Conjectures/PerdewSunFx/N2/MonopoleTransfer.lean
  - Conjectures/PerdewSunFx/N2/Multipoles.lean
  - Conjectures/PerdewSunFx/N2/Newton.lean
  - Conjectures/PerdewSunFx/N2/RadialN2Bound.lean
  - Conjectures/PerdewSunFx/N2/ShellKernels.lean
  - Conjectures/PerdewSunFx/N2/SlackCurvature.lean
  - Conjectures/PerdewSunFx/N2Bridge/AffineResidual.lean
  - Conjectures/PerdewSunFx/N2Bridge/AngularMoments.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleOperator.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/LogRadius.lean
  - Conjectures/PerdewSunFx/N2Bridge/NewtonShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/PairCoordinates.lean
  - Conjectures/PerdewSunFx/N2Bridge/PolarTransport.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialCoulomb.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialSlaterN2.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialVolume.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellForm.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellL2.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellData.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellEnergy.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereMeasure.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/VectorShell.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Axis.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Collect.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Cover.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChecks.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk100.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk101.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk102.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk103.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk104.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk105.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk106.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk107.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk108.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk109.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk110.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk111.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk112.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk113.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk114.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk115.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk116.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk117.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk118.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk119.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk120.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk121.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk122.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk123.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk124.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk125.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk126.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk127.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk128.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk129.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk130.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk131.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk132.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk133.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk134.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk135.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk136.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk137.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk138.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk139.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk140.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk141.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk142.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk143.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk144.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk145.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk146.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk147.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk148.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk149.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk150.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk151.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk152.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk153.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk154.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk155.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk156.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk157.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk158.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk159.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk16.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk17.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk18.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk19.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk20.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk21.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk22.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk23.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk24.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk25.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk26.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk27.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk28.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk29.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk30.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk31.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk32.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk33.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk34.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk35.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk36.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk37.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk38.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk39.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk40.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk41.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk42.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk43.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk44.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk45.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk46.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk47.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk48.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk49.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk50.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk51.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk52.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk53.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk54.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk55.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk56.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk57.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk58.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk59.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk60.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk61.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk62.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk63.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk64.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk65.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk66.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk67.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk68.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk69.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk70.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk71.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk72.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk73.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk74.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk75.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk76.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk77.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk78.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk79.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk80.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk81.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk82.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk83.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk84.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk85.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk86.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk87.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk88.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk89.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk90.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk91.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk92.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk93.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk94.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk95.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk96.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk97.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk98.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk99.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Curvature.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Envelope.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Exchange.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Inputs.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Joins.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Literals.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120MainBound.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Model.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Packing.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly190.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly300.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly94.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Profiles.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Radial.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk16.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk17.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleData.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleProof.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Samples.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Sectors.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Tail.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Taylor.lean
  - Conjectures/PerdewSunFx/DERIVATION.md
  - Conjectures/PerdewSunFx/README.md
  - Conjectures/PerdewSunFx/certificates/lean_sub120_cert.json
  - Conjectures/PerdewSunFx/certificates/record_cert.json
  - Conjectures/PerdewSunFx/paper/data/README.md
  - Conjectures/PerdewSunFx/paper/data/search_gaussian_states.json
  - Conjectures/PerdewSunFx/paper/data/search_spectral_droplets.json
  - Conjectures/PerdewSunFx/paper/main.bbl
  - Conjectures/PerdewSunFx/paper/main.tex
  - Conjectures/PerdewSunFx/paper/make_figures.py
  - Conjectures/PerdewSunFx/paper/refs.bib
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-PerdewSun-ExactExchangeBound-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 61
audited_declarations:
  - PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159
  - PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992
  - PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120
  - PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound
  - PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
  - PerdewSunFx.N2.sphereArea_real_univ
  - PerdewSunFx.N2.polar_preserves
  - PerdewSunFx.N2.integral_spherical_coordinates
  - PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
  - PerdewSunFx.N2.measurePreserving_sphereRadius
  - PerdewSunFx.N2.measurePreserving_radius
  - PerdewSunFx.N2.radialVolume_ae_pos
  - PerdewSunFx.N2.integral_radialVolume
  - PerdewSunFx.N2.integral_norm_eq_radialVolume
  - PerdewSunFx.N2.integrable_norm_iff_radialVolume
  - PerdewSunFx.N2.integral_sphereProbability
  - PerdewSunFx.N2.integral_radialVolume_sphereProbability
  - PerdewSunFx.N2.sphereArea_integral_inner
  - PerdewSunFx.N2.sphereArea_map_inner
  - PerdewSunFx.N2.sphereProbability_integral_zonal
  - PerdewSunFx.N2.sphereLinear_mean
  - PerdewSunFx.N2.sphereLinear_second_moment
  - PerdewSunFx.N2.shellLinear_memLp_top
  - PerdewSunFx.N2.dipoleProjection_orthogonal
  - PerdewSunFx.N2.sphere_zonal_linear_moment
  - PerdewSunFx.N2.measurePreserving_shellPairPoint
  - PerdewSunFx.N2.integral_shellPairPoint
  - PerdewSunFx.N2.sphere_shell_distance
  - PerdewSunFx.N2.sphereArea_newton_shell
  - PerdewSunFx.N2.sphereArea_dipole_shell
  - PerdewSunFx.N2.sphereProbability_newton_shell
  - PerdewSunFx.N2.lintegral_radial_coulomb
  - PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf
  - PerdewSunFx.N2.finiteCoulomb_radial_iff
  - PerdewSunFx.N2.shellForm_integrable
  - PerdewSunFx.N2.shellForm_symmetric
  - PerdewSunFx.N2.shellForm_schur_add
  - PerdewSunFx.N2.unitShellKernel_L2_bound
  - PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
  - PerdewSunFx.N2.unitShellKernel_continuous
  - PerdewSunFx.N2.shellForm_mean_zero_dipole_add
  - PerdewSunFx.N2.shellForm_mean_zero_dipole
  - PerdewSunFx.N2.shellForm_covariance_dipole
  - PerdewSunFx.N2.shell_affine_residual_bound
  - PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
  - PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable
  - PerdewSunFx.N2.radialDipoleTerm_ae_nonneg
  - PerdewSunFx.N2.radial_dipole_mass_two
  - PerdewSunFx.N2.norm_blochPoint_le_one
  - PerdewSunFx.N2.blochPoint_aestronglyMeasurable
  - PerdewSunFx.N2.norm_shellMeanBloch_le_one
  - PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable
  - PerdewSunFx.N2.radialNonradialDeficit_nonneg
  - PerdewSunFx.N2.radial_spin_balance
  - PerdewSunFx.N2.spin_radial_bound
  - PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton
  - PerdewSunFx.N2.n2_radial_exchange_monopole_split
  - PerdewSunFx.N2.radialSlaterN2_deficit
  - PerdewSunFx.N2.radialSlaterN2_bound
```

- **`checks.symbol`**: All 61 registered FQNs across the 19 registered modules (`Sub120/Sub120MainBound` 7 + 18 `N2Bridge/*` modules 54) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. The entire `Conjectures/PerdewSunFx/` directory tree (all 290 Lean files including generated `Sub120` cover/sample chunks, plus all suite Markdown/TeX files), the `formalization.yaml` entry block, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `9708f572` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `Sub120/Sub120MainBound.lean:44–63` bounds exact exchange by a rational coefficient times the density integral (requiring a positive finite denominator for ratio forms); `N2Bridge/RadialSlaterN2.lean:106–126` requires radially symmetric total density, finite Coulomb energy, integrability, `C ≥ 27/25`, and a supplied one-electron radial bound at `C`.
- **`checks.strength`**: Unchanged from `v1`: kernel-checked `Sub120` Slater bounds (`1.1158556` polarized, `0.8856552` unpolarized, enhancement factor `2997917/2500000 = 1.1991668 < 6/5`) and the exact two-electron radial transfer theorem (`1/1000` deficit) through spherical-measure, Newton-shell, and Bloch-vector modules match `paper/main.tex` and `PAPERS.md:41` (61 `QuantumChemistry` declarations). `SA-Conjecture-PerdewSun-ExactExchangeBound-v1` derived `stale` at `d3ab7113` solely because global `PAPERS.md` was regenerated by unrelated catalog additions; global `PAPERS.md` is dropped from `watched_files` while expanding local coverage to all 301 git-tracked files under `Conjectures/PerdewSunFx/` (all 290 suite `.lean` files including the generated `Sub120` cover/sample proof dependencies plus all 11 suite documentation, manuscript, bibliography, script, and certificate/data files) together with `lake-manifest.json` and `lean-toolchain` (303 watched files total).
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: does not prove the full optimal-constant Perdew–Sun conjecture (`C_pol = C_1`); the manuscript's sharper non-kernel constant (`1.1094715`) and larger paper-level deficit (`0.01260856` vs Lean's `1/1000`) lie outside the 61 registered declarations; the `N = 2` transfer applies strictly to radially symmetric total densities with `C ≥ 27/25`. Note that all generated `Sub120` cover/sample chunk `.lean` files were also verified byte-identical `9708f572..d3ab7113`.
- **`evidence`**: Primary references: Companion paper `Conjectures/PerdewSunFx/paper/main.tex` (`eq:exdef`, `eq:fxdef`, `eq:ltonefive`, `eq:n2monopole`, `eq:n2transfer`, `sec:tier3`; `DERIVATION.md`; `README.md`; Zenodo DOI `10.5281/zenodo.25106406`). Diff `9708f572..d3ab7113` across all 301 tracked files in `Conjectures/PerdewSunFx/` plus `lake-manifest.json` and `lean-toolchain` (all 303 `v2` watched files) and the `formalization.yaml` entry block is empty. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.Sub120.Sub120MainBound \
  PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159 PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857 PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992 \
  PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120 PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound \
  PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereMeasure PerdewSunFx.N2.sphereArea_real_univ PerdewSunFx.N2.polar_preserves PerdewSunFx.N2.integral_spherical_coordinates PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PolarTransport PerdewSunFx.N2.measurePreserving_sphereRadius PerdewSunFx.N2.measurePreserving_radius
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialVolume \
  PerdewSunFx.N2.radialVolume_ae_pos PerdewSunFx.N2.integral_radialVolume PerdewSunFx.N2.integral_norm_eq_radialVolume \
  PerdewSunFx.N2.integrable_norm_iff_radialVolume PerdewSunFx.N2.integral_sphereProbability PerdewSunFx.N2.integral_radialVolume_sphereProbability
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereProjection PerdewSunFx.N2.sphereArea_integral_inner PerdewSunFx.N2.sphereArea_map_inner
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleProjection \
  PerdewSunFx.N2.sphereProbability_integral_zonal PerdewSunFx.N2.sphereLinear_mean PerdewSunFx.N2.sphereLinear_second_moment \
  PerdewSunFx.N2.shellLinear_memLp_top PerdewSunFx.N2.dipoleProjection_orthogonal
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AngularMoments PerdewSunFx.N2.sphere_zonal_linear_moment
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PairCoordinates PerdewSunFx.N2.measurePreserving_shellPairPoint PerdewSunFx.N2.integral_shellPairPoint
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.NewtonShell PerdewSunFx.N2.sphere_shell_distance PerdewSunFx.N2.sphereArea_newton_shell PerdewSunFx.N2.sphereArea_dipole_shell
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialCoulomb PerdewSunFx.N2.sphereProbability_newton_shell PerdewSunFx.N2.lintegral_radial_coulomb PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf PerdewSunFx.N2.finiteCoulomb_radial_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellForm PerdewSunFx.N2.shellForm_integrable PerdewSunFx.N2.shellForm_symmetric PerdewSunFx.N2.shellForm_schur_add
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellL2 PerdewSunFx.N2.unitShellKernel_L2_bound PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleOperator PerdewSunFx.N2.unitShellKernel_continuous PerdewSunFx.N2.shellForm_mean_zero_dipole_add PerdewSunFx.N2.shellForm_mean_zero_dipole PerdewSunFx.N2.shellForm_covariance_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AffineResidual PerdewSunFx.N2.shell_affine_residual_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.VectorShell PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.LogRadius PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable PerdewSunFx.N2.radialDipoleTerm_ae_nonneg PerdewSunFx.N2.radial_dipole_mass_two
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellData \
  PerdewSunFx.N2.norm_blochPoint_le_one PerdewSunFx.N2.blochPoint_aestronglyMeasurable PerdewSunFx.N2.norm_shellMeanBloch_le_one \
  PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable PerdewSunFx.N2.radialNonradialDeficit_nonneg PerdewSunFx.N2.radial_spin_balance
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellEnergy PerdewSunFx.N2.spin_radial_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialSlaterN2 PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton PerdewSunFx.N2.n2_radial_exchange_monopole_split PerdewSunFx.N2.radialSlaterN2_deficit PerdewSunFx.N2.radialSlaterN2_bound
```

### SA-M1-B1-v1


```yaml
record_id: SA-M1-B1-v1
audit_kind: catalog_entry
entry_id: M1-B1
module: Papers/DeficiencyTheory
watched_files:
  - Papers/DeficiencyTheory/Birch.lean
  - Papers/DeficiencyTheory/D1TAssembly.lean
  - Papers/DeficiencyTheory/D1TGluing.lean
  - Papers/DeficiencyTheory/D1TSignCompatibility.lean
  - Papers/DeficiencyTheory/D1TSingleLinkage.lean
  - Papers/DeficiencyTheory/DZTAssembly.lean
  - Papers/DeficiencyTheory/DZTNoPosEq.lean
  - Papers/DeficiencyTheory/DZTStability.lean
  - Papers/DeficiencyTheory/Defs.lean
  - Papers/DeficiencyTheory/DirectedLaplacian.lean
  - Papers/DeficiencyTheory/README.md
  - Papers/DeficiencyTheory/README.zh-CN.md
  - Papers/DeficiencyTheory/Statement.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
  - Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posEquilibrium
  - Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posPeriodic
  - Papers.DeficiencyTheory.dzt_weaklyReversible_existsUnique_complexBalanced
  - Papers.DeficiencyTheory.dzt_weaklyReversible_locallyAsymptoticallyStable
  - Papers.DeficiencyTheory.dzt_weaklyReversible_no_nonconstant_posPeriodic
  - Papers.DeficiencyTheory.d1t_existsUnique_of_exists_posEquilibrium
  - Papers.DeficiencyTheory.d1t_atMostOne_posEquilibrium
  - Papers.DeficiencyTheory.d1t_weaklyReversible_existsUnique
```

- **`checks.symbol`**: The 8 registered theorems are the Feinberg deficiency-zero and deficiency-one results. DZT branch (`Statement.lean:28–64`): without weak reversibility a `δ=0` network with `PosRates` has no positive equilibrium (`dzt_not_weaklyReversible_no_posEquilibrium`) and no positive periodic orbit, even constant (`…no_posPeriodic`); with weak reversibility each positive compatibility class has a unique positive equilibrium, every positive equilibrium is complex-balanced (`…existsUnique_complexBalanced`), each is locally asymptotically stable within its class (`…locallyAsymptoticallyStable`), and no non-constant positive periodic orbit exists (`…no_nonconstant_posPeriodic`).
- **`checks.premises`**: Every theorem carries the load-bearing hypotheses explicitly: `HasDistinctComplexes` (one graph vertex per distinct complex vector, injectivity of `complexVec`), `PosRates k`, `deficiency = 0`, and for D1T the `DeficiencyOneHypotheses` bundle (`Defs.lean:33–39`: each linkage class has deficiency ≤ 1, the linkage deficiencies sum to the network deficiency, and each linkage class has a unique terminal strong linkage class). These are exactly Feinberg's structural conditions, not vacuous: `d1t_atMostOne_posEquilibrium` is derived from `d1t_existsUnique_of_exists_posEquilibrium` instantiated with the given equilibrium, so it does not quietly assume existence.
- **`checks.strength`**: Local asymptotic stability is stated **locally** within the compatibility class (`LocallyAsymptoticallyStableWithin (Set.ofPred (PosCompatClass x)) …`), matching Feinberg's DZT; global convergence is **not** claimed here (it is the GAC, handled in `M1-B2`). No hidden weakening of the equilibrium/uniqueness claims; the periodic-orbit exclusions quantify over all positive periodic solutions (`Defs.lean:16–28`).
- **`boundaries`**: Isothermal mass-action only; non-isothermal reactors are explicitly out of scope (`README.md:65–67`). Results are combinatorial-structure + rate-positivity statements, no thermodynamic premise. Parallel reaction channels may carry independent positive rates. `deficiency` and `DeficiencyOneHypotheses` are computed from the Core library's complex/incidence maps, whose own faithfulness is covered by the `M1-Network`/`M1-MassAction`/`M1-Flow` core records.
- **`evidence`**: Catalog entry `M1-B1` (`Feinberg Deficiency Zero and Deficiency One Theorems`, domain `Kinetics`, kind `paper`). Source evidence: M. Feinberg, *Chem. Eng. Sci.* 42 (1987) 2229–2268 (deficiency-zero and deficiency-one theorems); README reference and theorem mapping (`README.md:7,13–24`) match the registered set verbatim. `standard_only` CI-certified on this commit; this review was static.. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.DeficiencyTheory.Statement \
  Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posEquilibrium Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posPeriodic Papers.DeficiencyTheory.dzt_weaklyReversible_existsUnique_complexBalanced \
  Papers.DeficiencyTheory.dzt_weaklyReversible_locallyAsymptoticallyStable Papers.DeficiencyTheory.dzt_weaklyReversible_no_nonconstant_posPeriodic Papers.DeficiencyTheory.d1t_existsUnique_of_exists_posEquilibrium \
  Papers.DeficiencyTheory.d1t_atMostOne_posEquilibrium Papers.DeficiencyTheory.d1t_weaklyReversible_existsUnique
```

### SA-M1-B2-v1


```yaml
record_id: SA-M1-B2-v1
audit_kind: catalog_entry
entry_id: M1-B2
module: Papers/ComplexBalancedGAC
watched_files:
  - Papers/ComplexBalancedGAC/AndersonPersistence.lean
  - Papers/ComplexBalancedGAC/BalancedFlux.lean
  - Papers/ComplexBalancedGAC/BoundedSpeedDescent.lean
  - Papers/ComplexBalancedGAC/ComparatorAdapter.lean
  - Papers/ComplexBalancedGAC/Defs.lean
  - Papers/ComplexBalancedGAC/EntropyDissipation.lean
  - Papers/ComplexBalancedGAC/GeneralGAC.lean
  - Papers/ComplexBalancedGAC/MassActionODE.lean
  - Papers/ComplexBalancedGAC/NetworkNormalization.lean
  - Papers/ComplexBalancedGAC/PersistenceTransport.lean
  - Papers/ComplexBalancedGAC/PositiveEquilibria.lean
  - Papers/ComplexBalancedGAC/README.md
  - Papers/ComplexBalancedGAC/README.zh-CN.md
  - Papers/ComplexBalancedGAC/SingleLinkageGAC.lean
  - Papers/ComplexBalancedGAC/Statement.lean
  - Papers/ComplexBalancedGAC/StoichiometricClass.lean
  - Papers/ComplexBalancedGAC/TopTier.lean
  - Papers/ComplexBalancedGAC/WiufBoundaryFiniteness.lean
  - Papers/ComplexBalancedGAC/WiufChetaevInequalities.lean
  - Papers/ComplexBalancedGAC/WiufClassCoercivity.lean
  - Papers/ComplexBalancedGAC/WiufExclusion.lean
  - Papers/ComplexBalancedGAC/WiufFrozenBalance.lean
  - Papers/ComplexBalancedGAC/WiufMainTheorem.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ComparatorChallenges/ComplexBalancedGAC.lean
  - Conjectures/ComplexBalancedGAC.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/BoundedPersistence.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 4
audited_declarations:
  - Papers.ComplexBalancedGAC.single_linkage_complex_balanced_gac
  - Papers.ComplexBalancedGAC.wiuf_2026_complex_balanced_gac
  - Papers.ComplexBalancedGAC.wiuf_2026_local_boundary_exclusion
  - Papers.ComplexBalancedGAC.general_complex_balanced_gac
```

- **`checks.symbol`**: `ComplexBalancedGACAt N k x₀` (`Flow.lean:94`) is the genuine, un-weakened GAC statement at `x₀`: a unique positive complex-balanced equilibrium `xStar` in the positive compatibility class, existence of a global forward solution, and — quantified over **every** global forward solution from `x₀` — positivity for all `t ≥ 0`, convergence `Tendsto x atTop (𝓝 xStar)`, and forward uniqueness on `[0,∞)`. `general_complex_balanced_gac` (`Statement.lean:62–66`) proves this from only `PosRates`, a positive complex-balanced witness, and `IsPos x₀`; the universal-over-all-solutions clause is discharged via the forward-uniqueness theorem `forward_unique` (`PersistenceTransport.lean:23–31`), and persistence/boundedness via `persistent_solution` (`:34–70`). `single_linkage_complex_balanced_gac` is Anderson (2011); the two `wiuf_2026_*` theorems are stated with Wiuf's realisable-siphon and diamond hypotheses as explicit premises (`Statement.lean:31–60`).
- **`checks.premises`**: Hypotheses are explicit and not vacuous: positive rates, a positive complex-balanced witness, positive initial state. `wiuf_2026_local_boundary_exclusion` additionally and honestly requires a strictly positive complement-limit `b` (positivity along the trajectory does not supply it — noted at `Statement.lean:40–45` and `README.md:38`) and concludes a lower bound on the **norm of the σ-coordinate vector**, not per-coordinate positivity. `RealisableSiphon` bundles nonemptiness + siphon property + an exact zero-set witness.
- **`checks.strength`**: The registered statements faithfully represent the GAC with no weakening. The caveat is a **provenance/kernel-boundary** one: the entire hard mathematical content of `general_complex_balanced_gac` — weakly-reversible bounded persistence, `bounded_persistent_of_weaklyReversible` (`vendor/…/BoundedPersistence.lean:75–86`, a uniform `ε ≤ xᵢ(t) ≤ ε⁻¹` invariant-polytope result) — lives in the 71-file vendored `vendor/openai-math-persistence/` tree adapted from `openai/math` and `BitMiracle-AI/detailed-balance-gac`. **Caveat (`verified_with_caveats`)**: Two disclosed caveats: (1) provenance/trust boundary — the core bounded-persistence input (`bounded_persistent_of_weaklyReversible`) for `general_complex_balanced_gac` lives in the 71-file vendored `vendor/openai-math-persistence/` library (token-clean and CI-compiled, disclosed in `README.md:58–62`, but not independently re-audited line-by-line here); (2) minor doc navigation slip — `README.md:54` / `README.zh-CN.md:55` credit `TopTier.lean` with assembling the top-level theorems whereas `TopTier.lean` handles Anderson dominant-monomial tiers and the 4 public theorems are assembled in `Statement.lean` (`README.md:9` also omits Wiuf's arXiv citation already listed in `formalization.yaml:100–104`).
- **`boundaries`**: Finite mass-action networks. The three GAC theorems have distinct hypothesis sets and are explicitly **not** a single result at increasing strength (`README.md:33–38`). `marpaia/crnt-lean` is acknowledged as independent prior art and is **not** depended on or audited. Regimes outside the stated hypotheses are separate generalization problems, not unproved cases (`README.md:75–77`).
- **`evidence`**: Catalog entry `M1-B2` (`Complex-Balanced Global Attractor Conjecture`, domain `Kinetics`, kind `paper`). Source evidence: Anderson, *SIAM J. Appl. Math.* 71 (2011) 1487–1508; Wiuf (2026) Thm 7.2 / Thm 1.2; Craciun-type general complex-balanced GAC. Vendored provenance under `vendor/openai-math-persistence/ATTRIBUTION.md`. `standard_only` CI-certified on this commit; this review was static and did not rebuild the vendored tree.. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ComplexBalancedGAC.Statement Papers.ComplexBalancedGAC.single_linkage_complex_balanced_gac Papers.ComplexBalancedGAC.wiuf_2026_complex_balanced_gac Papers.ComplexBalancedGAC.wiuf_2026_local_boundary_exclusion Papers.ComplexBalancedGAC.general_complex_balanced_gac
```

### SA-M1-A1-v1


```yaml
record_id: SA-M1-A1-v1
audit_kind: catalog_entry
entry_id: M1-A1
module: Papers/ElectrocatalysisHER_OER
watched_files:
  - Papers/ElectrocatalysisHER_OER/Defs.lean
  - Papers/ElectrocatalysisHER_OER/HER.lean
  - Papers/ElectrocatalysisHER_OER/OERConvergence.lean
  - Papers/ElectrocatalysisHER_OER/OERKingAltman.lean
  - Papers/ElectrocatalysisHER_OER/OERMonotonicity.lean
  - Papers/ElectrocatalysisHER_OER/README.md
  - Papers/ElectrocatalysisHER_OER/README.zh-CN.md
  - Papers/ElectrocatalysisHER_OER/Statement.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - ChemPaperLib/SurfaceAndCatalysis/Simplex.lean
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 8
audited_declarations:
  - Papers.ElectrocatalysisHER_OER.vht_2d_equiv_1d
  - Papers.ElectrocatalysisHER_OER.vht_existsUnique_ness_and_exp_convergence
  - Papers.ElectrocatalysisHER_OER.vht_ness_nonzero_current_of_overpotential
  - Papers.ElectrocatalysisHER_OER.vht_no_wegscheider_zero_current_counterexample
  - Papers.ElectrocatalysisHER_OER.vht_polarization_strictMono
  - Papers.ElectrocatalysisHER_OER.oer_existsUnique_steady_and_exp_convergence
  - Papers.ElectrocatalysisHER_OER.oer_polarization_strictMono_of_alpha_mem_Icc
  - Papers.ElectrocatalysisHER_OER.oer_polarization_ndc_of_alpha_not_mem_Icc
```

- **`checks.symbol`**: Volmer–Heyrovsky–Tafel (HER) and 4-step (OER) surface microkinetics on the coverage simplex. `vht_2d_equiv_1d` reduces the 2D site-conserved dynamics to the scalar ODE (`Statement.lean:16–22`). `vht_existsUnique_ness_and_exp_convergence` (`:24–32`) gives a positive decay rate, a unique interior steady state `s ∈ (0,1)`, uniqueness of forward solutions, invariance, and exponential convergence `|h t − s| ≤ |h₀ − s| e^{−γ t}`. `vht_ness_nonzero_current_of_overpotential` (`:34–42`) proves that under thermodynamic consistency a nonzero overpotential yields a true NESS (no detailed balance), strictly positive entropy production, and a nonzero current with the physically correct sign `η·I < 0`. `vht_no_wegscheider_zero_current_counterexample` (`:44–50`) is an explicit rational-rate witness of a zero-current steady state without detailed balance when the Wegscheider condition fails.
- **`checks.premises`**: Hypotheses are explicit and load-bearing: `r.Inward` (a convergence condition weaker than, and implied by, `r.Pos` — `Defs.lean:99–102`), full positivity of OER rate vectors, `ThermodynamicallyConsistent` for the current-sign claim (`:104–108`), and the `α ∈ [0,1]` / `α ∉ [0,1]` dichotomy for monotonicity vs NDC. The counterexample uses concrete literals `⟨3,1,1,3,5,1⟩`, `h = 1/2`.
- **`checks.strength`**: **Required revision (`needs_revision`)**: Suite README documentation (`Papers/ElectrocatalysisHER_OER/README.md:19,29–33` and `README.zh-CN.md:20,30–34`) omits the transfer-coefficient bounds `α_V, α_H ∈ [0, 1]` and positive base-rate/`f` premises when summarizing strict HER current monotonicity (`Statement.lean:52–54`, where `VHTBVParams` in `Defs.lean:64–83` enforces `α_V, α_H ∈ [0, 1]`). Dropping `α ∈ [0, 1]` falsifies monotonicity: with unit base rates, `f = 1`, and `α_V = α_H = 2`, `h = 1/2` is steady for all `u` with `J(u) = exp(2u) - exp(u)` and `J'(-log 4) = -1/8 < 0`. All 8 Lean theorems are sound and exclude this counterexample. **Minimal fix for `v2` re-audit**: Add `α_V, α_H ∈ [0, 1]` and positive base-rate/`f` bounds to the HER theorem row/assumptions in both `README.md` and `README.zh-CN.md`. (Lean proof assessment: "Global convergence" is on the physically correct state space — the closed coverage simplex — and is genuinely global over all simplex initial data, with explicit exponential rates, not a local linearization claim. No vacuous hypotheses; the NDC witness is an existence statement appropriately scoped as "monotonicity can fail", not a universal claim.)
- **`boundaries`**: Mean-field surface coverage simplex dynamics under Butler–Volmer potential coupling; the drive variable is dimensionless `u = −fη`. No transport, double-layer, or coverage-dependent lateral interactions beyond the VHT/4-step network. Current is in single-electron Faraday units. `OERKingAltman.lean` supplies the tree-weight steady-state machinery.
- **`evidence`**: Catalog entry `M1-A1` (`Non-Equilibrium Global Convergence and Monotonicity of HER/OER Electrocatalytic Microkinetics`, domain `Electrochemistry`, kind `paper`). Source evidence: Standard HER (Volmer/Heyrovsky/Tafel) and OER 4-step (`*/*OH/*O/*OOH`) microkinetics; Butler–Volmer kinetics; Wegscheider/detailed-balance conditions. Title (`PAPERS.md:77`) and README theorem mapping match the registered set. `standard_only` CI-certified; static review. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ElectrocatalysisHER_OER.Statement \
  Papers.ElectrocatalysisHER_OER.vht_2d_equiv_1d Papers.ElectrocatalysisHER_OER.vht_existsUnique_ness_and_exp_convergence Papers.ElectrocatalysisHER_OER.vht_ness_nonzero_current_of_overpotential \
  Papers.ElectrocatalysisHER_OER.vht_no_wegscheider_zero_current_counterexample Papers.ElectrocatalysisHER_OER.vht_polarization_strictMono Papers.ElectrocatalysisHER_OER.oer_existsUnique_steady_and_exp_convergence \
  Papers.ElectrocatalysisHER_OER.oer_polarization_strictMono_of_alpha_mem_Icc Papers.ElectrocatalysisHER_OER.oer_polarization_ndc_of_alpha_not_mem_Icc
```

### SA-M1-A2-v1


```yaml
record_id: SA-M1-A2-v1
audit_kind: catalog_entry
entry_id: M1-A2
module: Papers/FrumkinMultistationarity
watched_files:
  - Papers/FrumkinMultistationarity/Bifurcation.lean
  - Papers/FrumkinMultistationarity/Defs.lean
  - Papers/FrumkinMultistationarity/Monostability.lean
  - Papers/FrumkinMultistationarity/README.md
  - Papers/FrumkinMultistationarity/README.zh-CN.md
  - Papers/FrumkinMultistationarity/Statement.lean
  - Papers/FrumkinMultistationarity/WitnessA6Eta0.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/SurfaceAndCatalysis/Simplex.lean
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 11
audited_declarations:
  - Papers.FrumkinMultistationarity.frumkin_monostable_iff
  - Papers.FrumkinMultistationarity.frumkin_network_global_convergence
  - Papers.FrumkinMultistationarity.twoIntermJac_is_derivative
  - Papers.FrumkinMultistationarity.twoInterm_cycle_affinity
  - Papers.FrumkinMultistationarity.twoInterm_network_identification
  - Papers.FrumkinMultistationarity.twoInterm_matrix_threshold
  - Papers.FrumkinMultistationarity.twoInterm_steady_state_iff
  - Papers.FrumkinMultistationarity.twoInterm_monostable_of_le_four
  - Papers.FrumkinMultistationarity.twoInterm_global_convergence_of_le_four
  - Papers.FrumkinMultistationarity.twoInterm_tristable_window_of_gt_four
  - Papers.FrumkinMultistationarity.twoInterm_witness_a6_eta0
```

- **`checks.symbol`**: All 11 registered FQNs in `Papers/FrumkinMultistationarity` resolve uniquely with zero forbidden tokens (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`). Coverage-dependent (non-mass-action) Frumkin/Temkin surface networks. `FrumkinMonostableMatrix G := ∀ v, 0 ≤ vᵀ(Gv) + (frumkinL1 v)²` (`Defs.lean:25–26`); `frumkin_monostable_iff` (`Statement.lean:15–19`) characterizes it as unique solvability of the Frumkin equilibrium map for every `b`. `frumkin_network_global_convergence` (`:21–32`) gives a unique interior steady state, **unique** global convergence on the reduced closed simplex, invariance, and a unique steady current.
- **`checks.premises`**: `frumkin_monostable_iff` requires `Gᵀ = G`; the network convergence theorem requires `FrumkinMonostableMatrix net.G` (with `net.G` symmetric by construction) and `1 ≤ m`. `IsStableNode` is the full node condition `trace < 0 ∧ det > 0 ∧ trace² − 4·det > 0` (excludes a focus, `Defs.lean:127–128`); `IsNondegenerateSaddleNode` carries the complete fold conditions — zero eigenvalue, transversality `p·∂_η VF ≠ 0`, and nonzero quadratic center term (`:141–149`). `HasExactlyThreeOpenSteadyStates` includes the exhaustiveness clause (every open steady state is one of the three), so "tristable" is not an undercount.
- **`checks.strength`**: The monostability condition is a precise sufficient condition, and the `a ≤ 4 ⇔ monostable` threshold for the two-intermediate network is an exact biconditional, not a one-sided bound. The multistationarity witness is certified with strict numerical interval bounds, not asserted. The `twoIntermNetwork` honestly splits the Y channel into two equal parallel channels "solely to embed … in the uniform `Fin n × Fin m` indexing", and `twoInterm_network_identification` proves the embedding reproduces the direct vector field and current (`Defs.lean:98–112`, `Statement.lean:45–48`).
- **`boundaries`**: Mean-field lateral interactions (symmetric `G`); reduced coverage simplex. The monostability predicate is sufficient, not necessary (the companion `M4-A5` notes `twoIntermG 1` is monostable despite a negative diagonal). Hysteresis-free conclusions hold under the matrix condition; multistationarity is demonstrated only for the two-intermediate family.
- **`evidence`**: Catalog entry `M1-A2` (`Global Stability and Multistationarity Thresholds for Frumkin/Temkin Lateral-Interaction Surface Networks`, domain `SurfaceAndCatalysis`, kind `paper`). Source evidence: Frumkin/Temkin coverage-dependent adsorption kinetics; saddle-node (fold) bifurcation normal-form conditions. Title (`PAPERS.md:78`) matches. `standard_only` CI-certified; static review. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.FrumkinMultistationarity.Statement \
  Papers.FrumkinMultistationarity.frumkin_monostable_iff Papers.FrumkinMultistationarity.frumkin_network_global_convergence Papers.FrumkinMultistationarity.twoIntermJac_is_derivative \
  Papers.FrumkinMultistationarity.twoInterm_cycle_affinity Papers.FrumkinMultistationarity.twoInterm_network_identification Papers.FrumkinMultistationarity.twoInterm_matrix_threshold \
  Papers.FrumkinMultistationarity.twoInterm_steady_state_iff Papers.FrumkinMultistationarity.twoInterm_monostable_of_le_four Papers.FrumkinMultistationarity.twoInterm_global_convergence_of_le_four \
  Papers.FrumkinMultistationarity.twoInterm_tristable_window_of_gt_four Papers.FrumkinMultistationarity.twoInterm_witness_a6_eta0
```

### SA-M4-A4-v1


```yaml
record_id: SA-M4-A4-v1
audit_kind: catalog_entry
entry_id: M4-A4
module: Papers/ElectrocatalysisScalingWall
watched_files:
  - Papers/ElectrocatalysisScalingWall/Defs.lean
  - Papers/ElectrocatalysisScalingWall/README.md
  - Papers/ElectrocatalysisScalingWall/README.zh-CN.md
  - Papers/ElectrocatalysisScalingWall/ScalingWall.lean
  - Papers/ElectrocatalysisScalingWall/Statement.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 21
audited_declarations:
  - Papers.ElectrocatalysisScalingWall.oerSteps_sum
  - Papers.ElectrocatalysisScalingWall.oerScalingFamily_eq_oerSteps
  - Papers.ElectrocatalysisScalingWall.oerScalingFamily_pairSum
  - Papers.ElectrocatalysisScalingWall.oerScalingFamily_complementSum
  - Papers.ElectrocatalysisScalingWall.pair_le_sup
  - Papers.ElectrocatalysisScalingWall.inf_le_pair
  - Papers.ElectrocatalysisScalingWall.oer_scaling_wall_lower
  - Papers.ElectrocatalysisScalingWall.oer_overpotential_lower
  - Papers.ElectrocatalysisScalingWall.orr_overpotential_lower
  - Papers.ElectrocatalysisScalingWall.oer_sharp
  - Papers.ElectrocatalysisScalingWall.orr_sharp
  - Papers.ElectrocatalysisScalingWall.oer_wall_eq_iff
  - Papers.ElectrocatalysisScalingWall.oer_wall_eq_iff_lower
  - Papers.ElectrocatalysisScalingWall.oer_wall_value_3_2
  - Papers.ElectrocatalysisScalingWall.oer_wall_zero_at_c_eq_two_U
  - Papers.ElectrocatalysisScalingWall.wall_breaking_witness
  - Papers.ElectrocatalysisScalingWall.flat_face_sup_iff
  - Papers.ElectrocatalysisScalingWall.flat_face_overpotential_iff
  - Papers.ElectrocatalysisScalingWall.chain_wall
  - Papers.ElectrocatalysisScalingWall.chain_sharp
  - Papers.ElectrocatalysisScalingWall.chain_card
```

- **`checks.symbol`**: All 21 registered FQNs in `Papers/ElectrocatalysisScalingWall` resolve uniquely with zero forbidden tokens (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`). Four-electron OER/ORR thermodynamic scaling wall. `oerSteps` encodes the four one-electron step free energies with cycle closure `Σ ΔGᵢ = 4U` proved as `oerSteps_sum` (`Statement.lean:12–14`, `Defs.lean:28–29`). Under the linear `ΔG_OOH = ΔG_OH + c` scaling relation (`ModelAssumptions`, `Defs.lean:32–33`), `oerScalingFamily` parametrizes the admissible step vectors; `oer_scaling_wall_lower`, `oer_overpotential_lower`, `orr_overpotential_lower` give the lower bound `|c/2 − U| ≤` overpotential (`:38–49`), and `oer_sharp`/`orr_sharp` prove `|c/2 − U|` is an `IsSharpBound` — a lower bound **and attained** over the scaling family (`:51–59`, `IsSharpBound` def `Defs.lean:56–59`). `oer_wall_eq_iff`/`_lower` characterize the equality cases (`:61–69`).
- **`checks.premises`**: The sharp-bound and wall theorems quantify over the full scaling-constrained family (`a, b ∈ ℝ` free, i.e. all `ΔG_OH, ΔG_O`), so the bound is genuinely universal and the attainment witness (`oerWitness`) lies in that family. `flat_face_*` and `chain_sharp` carry the sum constraint `Σ dGᵢ = m·U` / `= 2mU` explicitly; `wall_breaking_witness` assumes `0 < U` and `c ≠ 2U`.
- **`checks.strength`**: The bound is proved sharp (attained), not merely a lower bound; `oer_wall_eq_iff` gives the full equality locus, so there is no gap between the stated wall and the true minimum. The famous `0.37 V` is an exact closed-form consequence, not a fitted number — the README stresses the theorems "quantify over all admissible step vectors, not over a fitted one" (`README.md:32`). **Caveat (`verified_with_caveats`)**: Minor mapping-step and command-scope caveats: `README.md:14` / `README.zh-CN.md:17` map the general scaling-family membership claim to `Statement.lean:16–18` (which already substitutes `OOH = a + c`), whereas the inner lemma taking independent `OOH` energy and `ModelAssumptions` is `ScalingWall.lean:33`; additionally `README.md:48–58` lists a partial 10/21 axiom-check snippet (full 21-FQN set is in `formalization.yaml`).
- **`boundaries`**: Thermodynamic-descriptor level only — `theoOverpotentialOER/ORR` is the standard "highest/lowest step free energy relative to `U`" computational descriptor (Nørskov/Rossmeisl), with **no kinetic content** (the `Defs.lean` docstrings say "thermodynamic overpotential"). The scaling relation is an empirical modelling hypothesis in `ModelAssumptions`, not derived. Energies in eV, potential in V, one electron per step. Self-contained on Mathlib (no `ChemPaperLib` import).
- **`evidence`**: Catalog entry `M4-A4` (`Universal scaling wall for four-electron OER/ORR and its exact breaking criterion`, domain `Electrochemistry`, kind `paper`). Source evidence: Universal OER/ORR scaling relation and the `~3.2 eV` `ΔG_OOH − ΔG_OH` offset giving the `~0.37 V` wall (Koper; Man et al.; Rossmeisl/Nørskov). Title (`PAPERS.md:79`) matches. `standard_only` CI-certified; static review. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ElectrocatalysisScalingWall.Statement \
  Papers.ElectrocatalysisScalingWall.oerSteps_sum Papers.ElectrocatalysisScalingWall.oerScalingFamily_eq_oerSteps Papers.ElectrocatalysisScalingWall.oerScalingFamily_pairSum \
  Papers.ElectrocatalysisScalingWall.oerScalingFamily_complementSum Papers.ElectrocatalysisScalingWall.pair_le_sup Papers.ElectrocatalysisScalingWall.inf_le_pair \
  Papers.ElectrocatalysisScalingWall.oer_scaling_wall_lower Papers.ElectrocatalysisScalingWall.oer_overpotential_lower Papers.ElectrocatalysisScalingWall.orr_overpotential_lower \
  Papers.ElectrocatalysisScalingWall.oer_sharp Papers.ElectrocatalysisScalingWall.orr_sharp Papers.ElectrocatalysisScalingWall.oer_wall_eq_iff \
  Papers.ElectrocatalysisScalingWall.oer_wall_eq_iff_lower Papers.ElectrocatalysisScalingWall.oer_wall_value_3_2 Papers.ElectrocatalysisScalingWall.oer_wall_zero_at_c_eq_two_U \
  Papers.ElectrocatalysisScalingWall.wall_breaking_witness Papers.ElectrocatalysisScalingWall.flat_face_sup_iff Papers.ElectrocatalysisScalingWall.flat_face_overpotential_iff \
  Papers.ElectrocatalysisScalingWall.chain_wall Papers.ElectrocatalysisScalingWall.chain_sharp Papers.ElectrocatalysisScalingWall.chain_card
```

### SA-M4-A5-v1


```yaml
record_id: SA-M4-A5-v1
audit_kind: catalog_entry
entry_id: M4-A5
module: Papers/NonIdealCRNT
watched_files:
  - Papers/NonIdealCRNT/Counterexample.lean
  - Papers/NonIdealCRNT/Defs.lean
  - Papers/NonIdealCRNT/FrumkinBridge.lean
  - Papers/NonIdealCRNT/GeneralizedLyapunov.lean
  - Papers/NonIdealCRNT/README.md
  - Papers/NonIdealCRNT/README.zh-CN.md
  - Papers/NonIdealCRNT/Statement.lean
  - Papers/NonIdealCRNT/Uniqueness.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - Papers/ComplexBalancedGAC/EntropyDissipation.lean
  - Papers/ComplexBalancedGAC/Statement.lean
  - Papers/FrumkinMultistationarity/Defs.lean
  - Papers/FrumkinMultistationarity/Monostability.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 24
audited_declarations:
  - Papers.NonIdealCRNT.nonIdealActivity_zero
  - Papers.NonIdealCRNT.isNonIdealComplexBalanced_zero_iff
  - Papers.NonIdealCRNT.nonIdealVF_zero
  - Papers.NonIdealCRNT.nonIdeal_reduces_to_ideal_gac
  - Papers.NonIdealCRNT.interQuad_nonneg
  - Papers.NonIdealCRNT.hornJacksonTerm_nonneg
  - Papers.NonIdealCRNT.hornJacksonTerm_eq_zero_iff
  - Papers.NonIdealCRNT.hornJacksonEnergy_eq_zero_iff
  - Papers.NonIdealCRNT.generalizedFreeEnergy_nonneg
  - Papers.NonIdealCRNT.generalizedFreeEnergy_eq_zero_iff
  - Papers.NonIdealCRNT.activityRatio_pos
  - Papers.NonIdealCRNT.log_activityRatio_eq
  - Papers.NonIdealCRNT.generalizedFreeEnergy_line
  - Papers.NonIdealCRNT.laplacian_eq_inflow_sub_outflow
  - Papers.NonIdealCRNT.dissipation_hasDerivAt
  - Papers.NonIdealCRNT.dissipation_hasDerivWithinAt_zero
  - Papers.NonIdealCRNT.dissipation_nonpos
  - Papers.NonIdealCRNT.dissipation_eq_zero_iff
  - Papers.NonIdealCRNT.nonIdealComplexBalanced_unique_pos
  - Papers.NonIdealCRNT.nonIdealBalanced_witness_identity
  - Papers.NonIdealCRNT.frumkinMonostableMatrix_of_psd
  - Papers.NonIdealCRNT.curvature_twoInterm_dir
  - Papers.NonIdealCRNT.curvature_twoInterm_dir_neg_iff
  - Papers.NonIdealCRNT.nonWR_posEquilibrium_not_persistent
```

- **`checks.symbol`**: All 24 registered FQNs in `Papers/NonIdealCRNT` resolve uniquely with zero forbidden tokens (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`). Non-ideal complex balance with activities `nonIdealActivity = monomial · exp(Σ yᵢ (Gx)ᵢ)` (`Defs.lean:27–30`). Reduction trio (`Statement.lean:18–29`): at `G = 0` the activity, complex-balance predicate and vector field all collapse to ideal mass action. `nonIdeal_reduces_to_ideal_gac` (`:31–42`) transports the full ideal GAC conclusion to the `G = 0` case. Lyapunov block: `generalizedFreeEnergy = hornJacksonEnergy + ½·interQuad G (x−c)` is non-negative and zero only at `x = c` for PSD `G` (`:62–72`); `dissipation_hasDerivAt`/`_hasDerivWithinAt_zero` identify its time-derivative along the non-ideal ODE with `−Σ k·activity·φ(ratio)` (`:98–117`); `dissipation_nonpos` and `dissipation_eq_zero_iff` prove it is ≤ 0, vanishing exactly when all complex activity ratios balance at both ends of every reaction (`:119–132`).
- **`checks.premises`**: Load-bearing and explicit: symmetry `Gᵀ = G` for the derivative/uniqueness identities; PSD `∀ v, 0 ≤ interQuad G v` for non-negativity and uniqueness; `PosRates`; a positive non-ideal complex-balanced reference; positive compositions. The README is precise that the algebraic dissipation sign/zero criteria hold for arbitrary `G` while the derivative and uniqueness results need symmetric (and, for uniqueness, PSD) `G` (`README.md:37–38`). `nonIdealComplexBalanced_unique_pos` concludes equality and does not assert existence.
- **`checks.strength`**: The title scopes the suite to "dissipation and uniqueness"; the README "Not formalized" section states plainly that **global convergence for the non-ideal (`G ≠ 0`) system is not proved** — there is a Lyapunov function with non-positive dissipation and uniqueness, but no LaSalle-type convergence argument (`README.md:67–69`). Full GAC-level convergence is established only for `G = 0` via `nonIdeal_reduces_to_ideal_gac`. No overclaiming. The counterexample is correctly framed as a counterexample to a sufficient-condition claim, not a classification.
- **`boundaries`**: Mean-field interaction matrix `G` (constant, composition-independent); thermodynamic loop-law filtering and composition-dependent `G` out of scope. Because `nonIdeal_reduces_to_ideal_gac` reuses `Papers.ComplexBalancedGAC` at `G = 0`, that single theorem inherits the vendored-persistence external boundary documented in `SA-M1-B2-v1`; the other 23 declarations are self-contained analytic/algebraic results. Statement file hash-locked in `scripts/statement_hashes.json`.
- **`evidence`**: Catalog entry `M4-A5` (`Generalized Horn-Jackson dissipation and uniqueness for non-ideal complex-balanced networks`, domain `Kinetics`, kind `paper`). Source evidence: Horn–Jackson complex balance and its generalized (activity-coefficient) free-energy/Lyapunov extension; Fowler–Frumkin lateral interactions. The suite formalizes a standard model rather than one publication (`README.md:5`). `standard_only` CI-certified; static review. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.NonIdealCRNT.Statement \
  Papers.NonIdealCRNT.nonIdealActivity_zero Papers.NonIdealCRNT.isNonIdealComplexBalanced_zero_iff Papers.NonIdealCRNT.nonIdealVF_zero \
  Papers.NonIdealCRNT.nonIdeal_reduces_to_ideal_gac Papers.NonIdealCRNT.interQuad_nonneg Papers.NonIdealCRNT.hornJacksonTerm_nonneg \
  Papers.NonIdealCRNT.hornJacksonTerm_eq_zero_iff Papers.NonIdealCRNT.hornJacksonEnergy_eq_zero_iff Papers.NonIdealCRNT.generalizedFreeEnergy_nonneg \
  Papers.NonIdealCRNT.generalizedFreeEnergy_eq_zero_iff Papers.NonIdealCRNT.activityRatio_pos Papers.NonIdealCRNT.log_activityRatio_eq \
  Papers.NonIdealCRNT.generalizedFreeEnergy_line Papers.NonIdealCRNT.laplacian_eq_inflow_sub_outflow Papers.NonIdealCRNT.dissipation_hasDerivAt \
  Papers.NonIdealCRNT.dissipation_hasDerivWithinAt_zero Papers.NonIdealCRNT.dissipation_nonpos Papers.NonIdealCRNT.dissipation_eq_zero_iff \
  Papers.NonIdealCRNT.nonIdealComplexBalanced_unique_pos Papers.NonIdealCRNT.nonIdealBalanced_witness_identity Papers.NonIdealCRNT.frumkinMonostableMatrix_of_psd \
  Papers.NonIdealCRNT.curvature_twoInterm_dir Papers.NonIdealCRNT.curvature_twoInterm_dir_neg_iff Papers.NonIdealCRNT.nonWR_posEquilibrium_not_persistent
```

### SA-M4-A6-v1


```yaml
record_id: SA-M4-A6-v1
audit_kind: catalog_entry
entry_id: M4-A6
module: Papers/NH3SynthesisMechanisms
watched_files:
  - Papers/NH3SynthesisMechanisms/Common.lean
  - Papers/NH3SynthesisMechanisms/ElectroLiSEI.lean
  - Papers/NH3SynthesisMechanisms/FalsificationKernel.lean
  - Papers/NH3SynthesisMechanisms/FrumkinTemkin.lean
  - Papers/NH3SynthesisMechanisms/MvKDegeneracy.lean
  - Papers/NH3SynthesisMechanisms/README.md
  - Papers/NH3SynthesisMechanisms/Statement.lean
  - Papers/NH3SynthesisMechanisms/VolcanoDecoupling.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - ChemPaperLib/Electrochemistry/NernstEquation.lean
  - ChemPaperLib/Kinetics/ArrheniusLaw.lean
  - ChemPaperLib/OrganicAndInorganic/KineticIsotopeEffect.lean
  - ChemPaperLib/SurfaceAndCatalysis/FowlerGuggenheim.lean
  - ChemPaperLib/SurfaceAndCatalysis/MarsVanKrevelen.lean
  - ChemPaperLib/SurfaceAndCatalysis/Simplex.lean
  - ChemPaperLib/SurfaceAndCatalysis/TemkinIsotherm.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 39
audited_declarations:
  - Papers.NH3SynthesisMechanisms.frumkin_equilibrium_exists_unique
  - Papers.NH3SynthesisMechanisms.frumkin_coverage_cap_iff
  - Papers.NH3SynthesisMechanisms.frumkin_strict_slope_and_log_deriv
  - Papers.NH3SynthesisMechanisms.frumkin_pure_dissoc_order_exact
  - Papers.NH3SynthesisMechanisms.frumkin_pure_dissoc_order_interval_bounds
  - Papers.NH3SynthesisMechanisms.frumkin_h_assisted_order_exact_and_ceiling
  - Papers.NH3SynthesisMechanisms.temkin_heterogeneous_pure_dissoc_order_neg
  - Papers.NH3SynthesisMechanisms.single_site_volcano_ceiling
  - Papers.NH3SynthesisMechanisms.electrochemical_che_overpotential_floor
  - Papers.NH3SynthesisMechanisms.bifunctional_minimax_and_breakthrough_iff
  - Papers.NH3SynthesisMechanisms.bifunctional_tof_general_comparison
  - Papers.NH3SynthesisMechanisms.bifunctional_tof_beats_sabatier_peak_symmetric
  - Papers.NH3SynthesisMechanisms.mvk_vacancy_equilibrium_orders
  - Papers.NH3SynthesisMechanisms.mvk_order_elimination_invariant
  - Papers.NH3SynthesisMechanisms.mvk_m0_m1_matched_beta_gamma_gap
  - Papers.NH3SynthesisMechanisms.mvk_m0_shared_kv_identity
  - Papers.NH3SynthesisMechanisms.mvk_prereduced_transient_nier_separability
  - Papers.NH3SynthesisMechanisms.sei_fe_from_fluxes
  - Papers.NH3SynthesisMechanisms.aqueous_her_suppression_and_sei_threshold
  - Papers.NH3SynthesisMechanisms.loss_ratio_and_share_from_fluxes
  - Papers.NH3SynthesisMechanisms.loss_ratio_to_share
  - Papers.NH3SynthesisMechanisms.loss_share_to_ratio
  - Papers.NH3SynthesisMechanisms.li_sei_parasitic_fe_supremum
  - Papers.NH3SynthesisMechanisms.sei_ceiling_requires_vanishing_flux
  - Papers.NH3SynthesisMechanisms.sei_loss_disjoint_threshold
  - Papers.NH3SynthesisMechanisms.sei_six_percent_ratio_overlap
  - Papers.NH3SynthesisMechanisms.sei_critical_ratio_endpoint
  - Papers.NH3SynthesisMechanisms.sei_eight_percent_ratio_disjoint
  - Papers.NH3SynthesisMechanisms.lih_competing_branch_fe_ceiling
  - Papers.NH3SynthesisMechanisms.lih_fe_ceiling_strict_anti
  - Papers.NH3SynthesisMechanisms.underpotential_window_width
  - Papers.NH3SynthesisMechanisms.bulk_li0_vs_underpotential_alloy_separability
  - Papers.NH3SynthesisMechanisms.rat_disjoint_witness_sound
  - Papers.NH3SynthesisMechanisms.box_cover_contrapositive_falsification_linear
  - Papers.NH3SynthesisMechanisms.box_cover_contrapositive_falsification_log
  - Papers.NH3SynthesisMechanisms.robust_low_pressure_order_separation_bound
  - Papers.NH3SynthesisMechanisms.uniform_low_pressure_gap_iff
  - Papers.NH3SynthesisMechanisms.harmonic_ratio_realization
  - Papers.NH3SynthesisMechanisms.single_point_inverse_kie_unidentifiable_zpe
```

- **`checks.symbol`**: 39 declarations in five families, each forwarding a module theorem of the same short name; the README mapping groups them A(7)+B(5)+C(5)+D(15)+E(7) = 39, matching `Statement.lean` section by section. (A) Fowler–Guggenheim equilibria and hydrogen reaction orders: `frumkin_equilibrium_exists_unique`, `frumkin_coverage_cap_iff`, `frumkin_strict_slope_and_log_deriv`, exact/interval pure-dissociative and H-assisted orders, and a negative-order Temkin heterogeneous integral result (`Statement.lean:24–78`). (B) volcano/bifunctional scaling: `single_site_volcano_ceiling` (unique minimizer), CHE overpotential floor, `IsLeast`/`IsGreatest` minimax and TOF comparisons (`:88–127`). (C) Mars–van-Krevelen vacancy order triple `(α,β,γ)` with `α = 1`, an order-elimination invariant `β + (3/2)γ`, `m=0/m=1` matching, and isotope-exchange `p → 0⁺` separability (`:137–183`).
- **`checks.premises`**: Every theorem states its positivity/interval hypotheses explicitly in-signature. The `formalization.yaml` note is accurate: the `b ≥ -2` branch of `frumkin_pure_dissoc_order_interval_bounds` needs only `a > -4` (no upper bound), while the other two branches keep their `[-W,W]`/`[-B,B]` interval hypotheses (`Statement.lean:52–59`); `mvk_*` results hold for every positive natural `ν` (physical use `ν ∈ {1,2}`); `robust_low_pressure_order_separation_bound`'s caller supplies the upper bound `A` on `a`. The FE "ceiling" is stated as `IsLUB` approached only as feed vanishes, never as attained (`li_sei_parasitic_fe_supremum`, `sei_ceiling_requires_vanishing_flux`), and the isotope results are existence-of-fit statements, correctly disclaimed as saying nothing about a specific catalyst (`README.md:196–200`).
- **`checks.strength`**: Results are exact analytic identities, sharp bounds, `IsLeast`/`IsGreatest`/`IsLUB` optimality, biconditionals and contrapositive exclusion — no linearization or vacuity. The box-cover "falsification" theorems prove only the logical implication from the supplied cover + enclosure + separation to exclusion; the README is explicit that Lean "constructs no cover and verifies no external envelope, interval-arithmetic certificate or measurement" (`README.md:191–195`), an accurately drawn external-vs-kernel boundary. **Caveat (`verified_with_caveats`)**: Three scope caveats: (1) `README.md:182–189` phrases a 'six-electron Butler–Volmer factor' whereas `ElectroLiSEI.lean:382–389` multiplies turnover by `6F` and passes `F/(RT)` to `ButlerVolmer` (electron stoichiometry and potential slope should be read separately); (2) fixed-vacancy transient theorem `Statement.lean:176–182` holds for all `ν : ℕ` including `ν = 0` (wider than the positive-natural prose summary in `README.md:98–100` / `formalization.yaml:1390`, with physical subdomain valid); (3) **commit-scope boundary**: this audit is pinned at `32cb8005` and watches only the 18 files present at `32cb8005` (`Papers/NH3SynthesisMechanisms/*.lean`, `Papers/NH3SynthesisMechanisms/README.md`, direct `ChemPaperLib` imports, `lake-manifest.json`, `lean-toolchain`) — the companion `README.zh-CN.md` and `paper/*` manuscript added later in PR #71 lie outside this `32cb8005` audit scope.
- **`boundaries`**: Mean-field Fowler–Guggenheim lateral interactions; continuous (not discrete) Temkin rank weight; one electron per CHE step; series kinetics with constant Arrhenius prefactors for TOF; fixed Butler–Volmer factors and adsorption constants as proton activity varies; single retained harmonic mode for zero-point isotope effects; algebraic FE at fixed proton activity. Commit-scope boundary: PR #71 additions (`Papers/NH3SynthesisMechanisms/README.zh-CN.md` and `paper/*`) were added after `32cb8005` and lie outside this `32cb8005` audit scope.
- **`evidence`**: Catalog entry `M4-A6` (`Ammonia Synthesis Mechanisms`, domain `SurfaceAndCatalysis`, kind `paper`). Source evidence: Fowler–Guggenheim/Temkin adsorption isotherms; Sabatier/volcano and bifunctional decoupling; Mars–van-Krevelen lattice-vacancy mechanism; lithium-mediated electrochemical N₂ reduction and SEI Faradaic efficiency; Bigeleisen–Mayer single-mode KIE. Verification block uses Lean `4.36.0` (`README.md:204–225`). Note: this record is pinned at `32cb8005` and watches only the 18 files present at `32cb8005`; `README.zh-CN.md` and `paper/*` introduced in PR #71 are outside this audit scope. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.NH3SynthesisMechanisms.Statement \
  Papers.NH3SynthesisMechanisms.frumkin_equilibrium_exists_unique Papers.NH3SynthesisMechanisms.frumkin_coverage_cap_iff Papers.NH3SynthesisMechanisms.frumkin_strict_slope_and_log_deriv \
  Papers.NH3SynthesisMechanisms.frumkin_pure_dissoc_order_exact Papers.NH3SynthesisMechanisms.frumkin_pure_dissoc_order_interval_bounds Papers.NH3SynthesisMechanisms.frumkin_h_assisted_order_exact_and_ceiling \
  Papers.NH3SynthesisMechanisms.temkin_heterogeneous_pure_dissoc_order_neg Papers.NH3SynthesisMechanisms.single_site_volcano_ceiling Papers.NH3SynthesisMechanisms.electrochemical_che_overpotential_floor \
  Papers.NH3SynthesisMechanisms.bifunctional_minimax_and_breakthrough_iff Papers.NH3SynthesisMechanisms.bifunctional_tof_general_comparison Papers.NH3SynthesisMechanisms.bifunctional_tof_beats_sabatier_peak_symmetric \
  Papers.NH3SynthesisMechanisms.mvk_vacancy_equilibrium_orders Papers.NH3SynthesisMechanisms.mvk_order_elimination_invariant Papers.NH3SynthesisMechanisms.mvk_m0_m1_matched_beta_gamma_gap \
  Papers.NH3SynthesisMechanisms.mvk_m0_shared_kv_identity Papers.NH3SynthesisMechanisms.mvk_prereduced_transient_nier_separability Papers.NH3SynthesisMechanisms.sei_fe_from_fluxes \
  Papers.NH3SynthesisMechanisms.aqueous_her_suppression_and_sei_threshold Papers.NH3SynthesisMechanisms.loss_ratio_and_share_from_fluxes Papers.NH3SynthesisMechanisms.loss_ratio_to_share \
  Papers.NH3SynthesisMechanisms.loss_share_to_ratio Papers.NH3SynthesisMechanisms.li_sei_parasitic_fe_supremum Papers.NH3SynthesisMechanisms.sei_ceiling_requires_vanishing_flux \
  Papers.NH3SynthesisMechanisms.sei_loss_disjoint_threshold Papers.NH3SynthesisMechanisms.sei_six_percent_ratio_overlap Papers.NH3SynthesisMechanisms.sei_critical_ratio_endpoint \
  Papers.NH3SynthesisMechanisms.sei_eight_percent_ratio_disjoint Papers.NH3SynthesisMechanisms.lih_competing_branch_fe_ceiling Papers.NH3SynthesisMechanisms.lih_fe_ceiling_strict_anti \
  Papers.NH3SynthesisMechanisms.underpotential_window_width Papers.NH3SynthesisMechanisms.bulk_li0_vs_underpotential_alloy_separability Papers.NH3SynthesisMechanisms.rat_disjoint_witness_sound \
  Papers.NH3SynthesisMechanisms.box_cover_contrapositive_falsification_linear Papers.NH3SynthesisMechanisms.box_cover_contrapositive_falsification_log Papers.NH3SynthesisMechanisms.robust_low_pressure_order_separation_bound \
  Papers.NH3SynthesisMechanisms.uniform_low_pressure_gap_iff Papers.NH3SynthesisMechanisms.harmonic_ratio_realization Papers.NH3SynthesisMechanisms.single_point_inverse_kie_unidentifiable_zpe
```

### SA-Conjecture-Clar-ZZ-Unimodality-v1


```yaml
record_id: SA-Conjecture-Clar-ZZ-Unimodality-v1
audit_kind: catalog_entry
entry_id: Conjecture-Clar-ZZ-Unimodality
module: Conjectures/ZZUnimodality
watched_files:
  - Conjectures/ZZUnimodality/BlockGraph.lean
  - Conjectures/ZZUnimodality/BlockGraph/BlockDecomposition.lean
  - Conjectures/ZZUnimodality/BlockGraph/BlockGraphIdentity.lean
  - Conjectures/ZZUnimodality/BlockGraph/CatacondensedGrammar.lean
  - Conjectures/ZZUnimodality/BlockGraph/WeightedForestCounterexample.lean
  - Conjectures/ZZUnimodality/Catacondensed.lean
  - Conjectures/ZZUnimodality/Catacondensed/Activity.lean
  - Conjectures/ZZUnimodality/Catacondensed/Applications.lean
  - Conjectures/ZZUnimodality/Catacondensed/Box.lean
  - Conjectures/ZZUnimodality/Catacondensed/BoxBands.lean
  - Conjectures/ZZUnimodality/Catacondensed/Boxes1.lean
  - Conjectures/ZZUnimodality/Catacondensed/Boxes2.lean
  - Conjectures/ZZUnimodality/Catacondensed/Boxes3.lean
  - Conjectures/ZZUnimodality/Catacondensed/CliqueExpansion.lean
  - Conjectures/ZZUnimodality/Catacondensed/CliqueTail.lean
  - Conjectures/ZZUnimodality/Catacondensed/Coupling.lean
  - Conjectures/ZZUnimodality/Catacondensed/Coverage.lean
  - Conjectures/ZZUnimodality/Catacondensed/Enclosure.lean
  - Conjectures/ZZUnimodality/Catacondensed/EnclosureData.lean
  - Conjectures/ZZUnimodality/Catacondensed/Exposed.lean
  - Conjectures/ZZUnimodality/Catacondensed/Geometry.lean
  - Conjectures/ZZUnimodality/Catacondensed/LowRanks.lean
  - Conjectures/ZZUnimodality/Catacondensed/Main.lean
  - Conjectures/ZZUnimodality/Catacondensed/Merge.lean
  - Conjectures/ZZUnimodality/Catacondensed/Moments.lean
  - Conjectures/ZZUnimodality/Catacondensed/Pointwise.lean
  - Conjectures/ZZUnimodality/Catacondensed/Prefix.lean
  - Conjectures/ZZUnimodality/Catacondensed/Price.lean
  - Conjectures/ZZUnimodality/Catacondensed/RankOrder.lean
  - Conjectures/ZZUnimodality/Catacondensed/RealLowRanks.lean
  - Conjectures/ZZUnimodality/Catacondensed/Statements.lean
  - Conjectures/ZZUnimodality/Catacondensed/Transfer.lean
  - Conjectures/ZZUnimodality/Catacondensed/Window.lean
  - Conjectures/ZZUnimodality/DERIVATION.md
  - Conjectures/ZZUnimodality/DarrochAndPinned.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Consequences.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Darroch.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Enumeration.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Geometry.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Pinned.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Pools.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Statements.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Templates.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Tile.lean
  - Conjectures/ZZUnimodality/DarrochAndPinned/Translation.lean
  - Conjectures/ZZUnimodality/HexagonalSystems.lean
  - Conjectures/ZZUnimodality/HexagonalSystems/CatacondensedBijection.lean
  - Conjectures/ZZUnimodality/HexagonalSystems/HexSystem.lean
  - Conjectures/ZZUnimodality/HexagonalSystems/RightHalfMonotone.lean
  - Conjectures/ZZUnimodality/HexagonalSystems/UnboundedLogConcavityFailure.lean
  - Conjectures/ZZUnimodality/Main.lean
  - Conjectures/ZZUnimodality/PericondensedPoset.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Boolean.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Core.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Covers.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Examples.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Filters.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Gate.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Gluing.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Intervals.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/LogConcavity.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/OrdinalSum.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Pinned.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/PinnedGeometry.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/PinnedPoset.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Spine.lean
  - Conjectures/ZZUnimodality/PericondensedPoset/Statements.lean
  - Conjectures/ZZUnimodality/README.md
  - Conjectures/ZZUnimodality/ShiftedUnimodality/CatacondensedUnimodality.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/CenteredReserveReduction.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/CenteredScalar.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/CenteredTails.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/ForestPrefix.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/ForestRepresentation.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/GraphDeletion.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/GraphFibers.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/LVZTable.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/MatchingTail.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/RootedTreeHardCore.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/SellittoGeometry.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/ShiftedWindow.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/ShiftedWindowAndSmallOrders.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/SmallFiberBounds.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/SmallOrderArithmetic.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/Statements.lean
  - Conjectures/ZZUnimodality/ShiftedUnimodality/TiltedMoments.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_faithful
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 86
audited_declarations:
  - ZZCatacondensedUnimod.Statements.catacondensed_small_unimodal
  - ZZCatacondensedUnimod.Statements.catacondensed_small_no_valley
  - ZZCatacondensedUnimod.Statements.catacondensed_right_half_antitone
  - ZZCatacondensedUnimod.Statements.acene_zzPoly_unimodal
  - ZZCatacondensedUnimod.Statements.general_catacondensed_zzPoly_unimodal
  - ZZCatacondensedUnimod.Statements.shifted_mean_ratio
  - ZZCatacondensedUnimod.Statements.mean_div_antitone
  - ZZCatacondensedUnimod.Statements.marked_prefix_upper
  - ZZCatacondensedUnimod.Statements.marked_prefix_strict
  - ZZCatacondensedUnimod.Statements.product_logConcave
  - ZZCatacondensedUnimod.Statements.clique_mark_inclusion_coupling
  - ZZCatacondensedUnimod.Statements.clique_partition_rank_ratio
  - ZZCatacondensedUnimod.Statements.clique_partition_mode_tail
  - ZZCatacondensedUnimod.Statements.straight_polynomials
  - ZZCatacondensedUnimod.Statements.straight_state
  - ZZCatacondensedUnimod.Statements.angular_state
  - ZZCatacondensedUnimod.Statements.node_costs
  - ZZCatacondensedUnimod.Statements.tail_merge
  - ZZCatacondensedUnimod.Statements.rank_boxes_cover
  - ZZCatacondensedUnimod.Statements.pointwise
  - ZZCatacondensedUnimod.Statements.low_rank_real_unimodal_step
  - ZZCatacondensedUnimod.Statements.certified_variance
  - ZZCatacondensedUnimod.Statements.certified_tail_price
  - ZZCatacondensedUnimod.Statements.activity_row_moments
  - ZZCatacondensedUnimod.Statements.lvz_table_checks
  - ZZDarrochAndPinned.Statements.darrochModeBound_holds
  - ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses
  - ZZDarrochAndPinned.Statements.pinnedSystem_zzPoly
  - ZZDarrochAndPinned.Statements.pinnedSystem_first_principles
  - ZZDarrochAndPinned.Statements.pinnedSystem_cubePoly
  - ZZDarrochAndPinned.Statements.pinnedSystem_reverse_shift
  - ZZDarrochAndPinned.Statements.pinnedSystem_roots
  - ZZDarrochAndPinned.Statements.pinnedSystem_variance_ratio
  - ZZDarrochAndPinned.Statements.pinnedSystem_ratio_tendsto
  - ZZDarrochAndPinned.Statements.pinnedSystem_ratio_500
  - ZZPericondensedPoset.Statements.cubePoly_eq_antichainPoly_shift
  - ZZPericondensedPoset.Statements.antichainPoly_coeff
  - ZZPericondensedPoset.Statements.antichainPoly_coeff_pos_of_le_width
  - ZZPericondensedPoset.Statements.cubePoly_coeff
  - ZZPericondensedPoset.Statements.cubePoly_right_half_strict_anti
  - ZZPericondensedPoset.Statements.cubePoly_eq_booleanIntervals
  - ZZPericondensedPoset.Statements.antichainEquivOrderIdeal_spec
  - ZZPericondensedPoset.Statements.booleanInterval_classification
  - ZZPericondensedPoset.Statements.principalFilter_orderIso
  - ZZPericondensedPoset.Statements.closedInterval_product_of_chains
  - ZZPericondensedPoset.Statements.upper_cover_degree_le_three
  - ZZPericondensedPoset.Statements.no_order_convex_ordinal_sum_iso
  - ZZPericondensedPoset.Statements.Spine.antichainPoly_spine
  - ZZPericondensedPoset.Statements.antichainPoly_C2305A9
  - ZZPericondensedPoset.Statements.cubePoly_C2305A9_coeffs
  - ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_C2305A9
  - ZZPericondensedPoset.Statements.cubePoly_combTree3073_coeffs
  - ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_combTree3073
  - ZZPericondensedPoset.Statements.pinned_shift
  - ZZPericondensedPoset.Statements.pinned_roots
  - ZZPericondensedPoset.Statements.pinned_moments
  - ZZPericondensedPoset.Statements.pinned_ratio_eq
  - ZZPericondensedPoset.Statements.pinned_ratio_tendsto
  - ZZPericondensedPoset.Statements.pinned_ratio_247
  - ZZPericondensedPoset.Statements.pinned_logConcave_unimodal
  - ZZPericondensedPoset.Statements.pinnedZZ_logConcave_unimodal
  - ZZPericondensedPoset.Statements.pinnedSystem_benzenoid
  - ZZPericondensedPoset.Statements.pinnedSystem_card
  - ZZUnimodalityProof.Statements.small_graph_unimodal
  - ZZUnimodalityProof.Statements.centered_reserve_of_box_certificate
  - ZZUnimodalityProof.Statements.forest_shift_unimodal
  - ZZUnimodalityProof.Statements.catacondensed_unimodal
  - ZZUnimodalityProof.Statements.sellitto_C52_unimodal
  - ZZUnimodalityProof.Statements.comb_unimodal
  - ZZUnimodalityProof.Statements.sellitto_C52_counts
  - ZZUnimodality.zz_log_concavity_unbounded_failure
  - ZZUnimodality.zz_log_concavity_false
  - ZZUnimodality.combTransfer_unbounded
  - ZZUnimodality.zzPoly_comb
  - ZZUnimodality.combSystem_card
  - ZZBlockGraph.catacondensed_zzPoly_eq_blockGraph_indepPoly_shift
  - ZZBlockGraph.catacondensed_shape_identity
  - ZZBlockGraph.acene_zzPoly
  - ZZBlockGraph.anthracene_zzPoly
  - ZZUnimodality.zzPoly_eq_indepPoly_shift
  - ZZUnimodality.clarCoverPairEquiv_marks
  - ZZBlockGraph.no_positive_weighted_forest_for_hex6
  - ZZBlockGraph.hex6_zzPoly
  - ZZUnimodality.IsCatacondensedTree.counts
  - ZZUnimodality.catacondensedTree_iff_dual_isTree
  - ZZUnimodality.right_half_antitone
```

- **`checks.symbol`**: 84 `.lean` modules; 10 registered entry modules exporting 86 decls. The 3 non-closure files are directory-level aggregators (`Main.lean`, `Catacondensed.lean`, …) not reached by the registered proofs — immaterial to soundness. The entry is a **conjecture** whose general case (ZZ/Clar-covering-polynomial unimodality for arbitrary benzenoids) is genuinely open. The registered statements do **not** claim the open conjecture; they are honestly-scoped partial/conditional/counterexample results, and the docs (`README.md`, `DERIVATION.md`) state the open status explicitly ("the ZZ unimodality conjecture for arbitrary pericondensed benzenoids remains open … Nothing here settles the general conjecture"). Line-level checks against the frozen `Statements` interfaces: `right_half_antitone` (`RightHalfMonotone.lean:2257`): for `p : ℕ[X]`, `natDegree ≤ 2k+1 ⟹ coeff(k+1) ≤ coeff(k)` of `p(X+1)`. Clean counting proof.
- **`checks.premises`**: The closure imports **only `Mathlib`** besides its own `Conjectures.ZZUnimodality.*` files. No vendored code, no `ChemPaperLib`, no external repo package. Kernel boundary is clean.
- **`checks.strength`**: **Required revision (`needs_revision`)**: Two suite-local documentation statements require tightening against the 86 Lean theorems: (1) `Conjectures/ZZUnimodality/DERIVATION.md:180–184` states that strong log-concavity 'forces a single mode', whereas `Catacondensed/RankOrder.lean:34–37` uses non-strict inequalities and `Catacondensed/Window.lean:11–13` permits tied modes to the right of the first mode (counterexample: `[1, 1]` gives `(2 + X)^2 = 4 + 4X + X^2` with tied modes at `k = 0, 1`); (2) `DERIVATION.md:194–196` and `README.md:49` describe strict prefix ascent as holding for all `k` below the marked mean, whereas `Catacondensed/Statements.lean:41–50` and `Prefix.lean:97–102` require `k + 1 ≤ μ(4/3)/4` plus nonzero polynomial and full-interval variance bounds (counterexample: `P = 1 + X` has marked mean `1/7 > 0` yet coefficients decrease `2 → 1` at `k = 0`). Also note `README.md:47–48` / `DERIVATION.md:202` should distinguish finite table checks from real-interval deductive steps. **Minimal fix for `v2` re-audit**: Revise `DERIVATION.md:180–184` to allow tied adjacent modes, restore `k + 1 ≤ μ(4/3)/4` and variance premises in `DERIVATION.md:194–196` & `README.md:49`, and scope 'kernel-decided' to finite table checks. (Lean proof assessment: All 86 Lean theorems are mathematically sound and kernel-checked under `standard_only`.)
- **`boundaries`**: Documentation/catalog precision issue only (0 broken Lean proofs). Applies within the explicit model hypotheses of `Conjectures/ZZUnimodality`.
- **`evidence`**: Catalog entry `Conjecture-Clar-ZZ-Unimodality` (`Clar (ZZ) polynomial of benzenoid systems: block-graph identity for catacondensed systems, unbounded log-concavity failure, Darroch mode bound, and infinite pericondensed families`, domain `OrganicAndInorganic`, kind `conjecture`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.Catacondensed.Statements \
  ZZCatacondensedUnimod.Statements.catacondensed_small_unimodal ZZCatacondensedUnimod.Statements.catacondensed_small_no_valley ZZCatacondensedUnimod.Statements.catacondensed_right_half_antitone \
  ZZCatacondensedUnimod.Statements.acene_zzPoly_unimodal ZZCatacondensedUnimod.Statements.general_catacondensed_zzPoly_unimodal ZZCatacondensedUnimod.Statements.shifted_mean_ratio \
  ZZCatacondensedUnimod.Statements.mean_div_antitone ZZCatacondensedUnimod.Statements.marked_prefix_upper ZZCatacondensedUnimod.Statements.marked_prefix_strict \
  ZZCatacondensedUnimod.Statements.product_logConcave ZZCatacondensedUnimod.Statements.clique_mark_inclusion_coupling ZZCatacondensedUnimod.Statements.clique_partition_rank_ratio \
  ZZCatacondensedUnimod.Statements.clique_partition_mode_tail ZZCatacondensedUnimod.Statements.straight_polynomials ZZCatacondensedUnimod.Statements.straight_state \
  ZZCatacondensedUnimod.Statements.angular_state ZZCatacondensedUnimod.Statements.node_costs ZZCatacondensedUnimod.Statements.tail_merge \
  ZZCatacondensedUnimod.Statements.rank_boxes_cover ZZCatacondensedUnimod.Statements.pointwise ZZCatacondensedUnimod.Statements.low_rank_real_unimodal_step \
  ZZCatacondensedUnimod.Statements.certified_variance ZZCatacondensedUnimod.Statements.certified_tail_price ZZCatacondensedUnimod.Statements.activity_row_moments \
  ZZCatacondensedUnimod.Statements.lvz_table_checks
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.DarrochAndPinned.Statements \
  ZZDarrochAndPinned.Statements.darrochModeBound_holds ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses ZZDarrochAndPinned.Statements.pinnedSystem_zzPoly \
  ZZDarrochAndPinned.Statements.pinnedSystem_first_principles ZZDarrochAndPinned.Statements.pinnedSystem_cubePoly ZZDarrochAndPinned.Statements.pinnedSystem_reverse_shift \
  ZZDarrochAndPinned.Statements.pinnedSystem_roots ZZDarrochAndPinned.Statements.pinnedSystem_variance_ratio ZZDarrochAndPinned.Statements.pinnedSystem_ratio_tendsto \
  ZZDarrochAndPinned.Statements.pinnedSystem_ratio_500
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.PericondensedPoset.Statements \
  ZZPericondensedPoset.Statements.cubePoly_eq_antichainPoly_shift ZZPericondensedPoset.Statements.antichainPoly_coeff ZZPericondensedPoset.Statements.antichainPoly_coeff_pos_of_le_width \
  ZZPericondensedPoset.Statements.cubePoly_coeff ZZPericondensedPoset.Statements.cubePoly_right_half_strict_anti ZZPericondensedPoset.Statements.cubePoly_eq_booleanIntervals \
  ZZPericondensedPoset.Statements.antichainEquivOrderIdeal_spec ZZPericondensedPoset.Statements.booleanInterval_classification ZZPericondensedPoset.Statements.principalFilter_orderIso \
  ZZPericondensedPoset.Statements.closedInterval_product_of_chains ZZPericondensedPoset.Statements.upper_cover_degree_le_three ZZPericondensedPoset.Statements.no_order_convex_ordinal_sum_iso \
  ZZPericondensedPoset.Statements.Spine.antichainPoly_spine ZZPericondensedPoset.Statements.antichainPoly_C2305A9 ZZPericondensedPoset.Statements.cubePoly_C2305A9_coeffs \
  ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_C2305A9 ZZPericondensedPoset.Statements.cubePoly_combTree3073_coeffs ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_combTree3073 \
  ZZPericondensedPoset.Statements.pinned_shift ZZPericondensedPoset.Statements.pinned_roots ZZPericondensedPoset.Statements.pinned_moments \
  ZZPericondensedPoset.Statements.pinned_ratio_eq ZZPericondensedPoset.Statements.pinned_ratio_tendsto ZZPericondensedPoset.Statements.pinned_ratio_247 \
  ZZPericondensedPoset.Statements.pinned_logConcave_unimodal ZZPericondensedPoset.Statements.pinnedZZ_logConcave_unimodal ZZPericondensedPoset.Statements.pinnedSystem_benzenoid \
  ZZPericondensedPoset.Statements.pinnedSystem_card
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.ShiftedUnimodality.Statements \
  ZZUnimodalityProof.Statements.small_graph_unimodal ZZUnimodalityProof.Statements.centered_reserve_of_box_certificate ZZUnimodalityProof.Statements.forest_shift_unimodal \
  ZZUnimodalityProof.Statements.catacondensed_unimodal ZZUnimodalityProof.Statements.sellitto_C52_unimodal ZZUnimodalityProof.Statements.comb_unimodal \
  ZZUnimodalityProof.Statements.sellitto_C52_counts
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.HexagonalSystems.UnboundedLogConcavityFailure \
  ZZUnimodality.zz_log_concavity_unbounded_failure ZZUnimodality.zz_log_concavity_false ZZUnimodality.combTransfer_unbounded \
  ZZUnimodality.zzPoly_comb ZZUnimodality.combSystem_card
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.BlockGraph.BlockGraphIdentity ZZBlockGraph.catacondensed_zzPoly_eq_blockGraph_indepPoly_shift ZZBlockGraph.catacondensed_shape_identity ZZBlockGraph.acene_zzPoly ZZBlockGraph.anthracene_zzPoly
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection ZZUnimodality.zzPoly_eq_indepPoly_shift ZZUnimodality.clarCoverPairEquiv_marks
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.BlockGraph.WeightedForestCounterexample ZZBlockGraph.no_positive_weighted_forest_for_hex6 ZZBlockGraph.hex6_zzPoly
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.HexagonalSystems.HexSystem ZZUnimodality.IsCatacondensedTree.counts ZZUnimodality.catacondensedTree_iff_dual_isTree
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.HexagonalSystems.RightHalfMonotone ZZUnimodality.right_half_antitone
```

### SA-M1-GAC-Conjecture-v1


```yaml
record_id: SA-M1-GAC-Conjecture-v1
audit_kind: catalog_entry
entry_id: M1-GAC-Conjecture
module: Conjectures/ComplexBalancedGAC.lean
watched_files:
  - Conjectures/ComplexBalancedGAC.lean
  - Papers/ComplexBalancedGAC/ComparatorAdapter.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ComparatorChallenges/ComplexBalancedGAC.lean
  - Papers/ComplexBalancedGAC/GeneralGAC.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 32cb800535f7c9bd7d490d3f010ecb3dfa157940
scope: full_registered_decls
derived_status: current
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 1
audited_declarations:
  - Papers.ComplexBalancedGAC.ComparatorAdapter.conjectures_complexBalancedGAC
```

- **`checks.symbol`**: The **registered statement is faithful and strong.** `Conjectures.ComplexBalancedGAC` (`Conjectures/ComplexBalancedGAC.lean`) quantifies over every finite mass-action `ReactionNetwork` with positive rates possessing a complex-balanced equilibrium, and asserts `ComplexBalancedGACAt` at every positive initial state. `ComplexBalancedGACAt` (`Flow.lean:94`) is a well-posed GAC predicate: existence of a global forward solution, uniqueness of the equilibrium in the positive compatibility class, forward positivity, convergence `Tendsto x atTop (𝓝 xStar)`, and trajectory uniqueness on `Ici 0`. The sibling comparator `comparator_globalAttractor` independently restates it against a minimal-import `ComparatorChallenges` formulation (good cross-check; not part of this entry's single decl but strengthens statement confidence).
- **`checks.premises`**: `general_complex_balanced_gac` assumes only `PosRates k`, `∃ c, IsPos c ∧ IsComplexBalanced k c`, `IsPos x₀`. Weak reversibility and persistence are **derived** (via `weaklyReversible` from complex balance, then `persistent_solution`), not assumed — matching the README "Assumptions" section.
- **`checks.strength`**: Registered Lean conclusions faithfully match the catalog scope (`Complex-balanced global attractor conjecture`) within disclosed caveats. **Caveat (`verified_with_caveats`)**: Two disclosed caveats: (1) vendored proof dependency — `conjectures_complexBalancedGAC` delegates its key bounded-persistence step (`bounded_persistent_of_weaklyReversible`) to the 71-file vendored `vendor/openai-math-persistence/` library (token-clean, CI-compiled, and disclosed in `Papers/ComplexBalancedGAC/README.md:58–62`, but not line-by-line re-audited here; any external claim should retain this vendored-dependency qualifier); (2) adjacent file-navigation slip in `Papers/ComplexBalancedGAC/README.md:54` / `README.zh-CN.md:55`, which describes `TopTier.lean` as assembling top-level statements instead of Anderson tier-slope lemmas (actual general assembly is in `GeneralGAC.lean:26–67` and `ComparatorAdapter.lean:12–17`).
- **`boundaries`**: the registered proof's hard content lives in a **vendored third-party library** `GACPersistence` (`vendor/openai-math-persistence/lean/GAC/Persistence/`, lakefile `srcDir` remap, module root `GAC.Persistence.BoundedPersistence`). It is kernel-checked Lean (not an axiom), so it is inside the kernel boundary — but it is not re-derived or theorem-by-theorem audited in this repo. The proof is a standard Horn–Jackson/LaSalle bounded-speed-descent argument (`GeneralGAC.lean`) whose single non-trivial input is `persistent_solution` (`PersistenceTransport.lean:34`), which calls the vendored `GAC.Persistence.bounded_persistent_of_weaklyReversible`.
- **`evidence`**: Catalog entry `M1-GAC-Conjecture` (`Complex-balanced global attractor conjecture`, domain `Kinetics`, kind `conjecture`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`32cb800535f7c9bd7d490d3f010ecb3dfa157940`); both blind semantic review sessions were strictly read-only source inspections without rebuilding the repository. Watched-file diff `32cb8005..0bedb18d` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ComplexBalancedGAC.ComparatorAdapter Papers.ComplexBalancedGAC.ComparatorAdapter.conjectures_complexBalancedGAC
```

### SA-M1-A1-v2


```yaml
record_id: SA-M1-A1-v2
audit_kind: catalog_entry
entry_id: M1-A1
module: Papers/ElectrocatalysisHER_OER
watched_files:
  - Papers/ElectrocatalysisHER_OER/Defs.lean
  - Papers/ElectrocatalysisHER_OER/HER.lean
  - Papers/ElectrocatalysisHER_OER/OERConvergence.lean
  - Papers/ElectrocatalysisHER_OER/OERKingAltman.lean
  - Papers/ElectrocatalysisHER_OER/OERMonotonicity.lean
  - Papers/ElectrocatalysisHER_OER/README.md
  - Papers/ElectrocatalysisHER_OER/README.zh-CN.md
  - Papers/ElectrocatalysisHER_OER/Statement.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - ChemPaperLib/SurfaceAndCatalysis/Simplex.lean
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_upstream_linter_refresh
derived_status: current
supersedes: SA-M1-A1-v1
auditors:
  claude: verified_faithful
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 8
audited_declarations:
  - Papers.ElectrocatalysisHER_OER.vht_2d_equiv_1d
  - Papers.ElectrocatalysisHER_OER.vht_existsUnique_ness_and_exp_convergence
  - Papers.ElectrocatalysisHER_OER.vht_ness_nonzero_current_of_overpotential
  - Papers.ElectrocatalysisHER_OER.vht_no_wegscheider_zero_current_counterexample
  - Papers.ElectrocatalysisHER_OER.vht_polarization_strictMono
  - Papers.ElectrocatalysisHER_OER.oer_existsUnique_steady_and_exp_convergence
  - Papers.ElectrocatalysisHER_OER.oer_polarization_strictMono_of_alpha_mem_Icc
  - Papers.ElectrocatalysisHER_OER.oer_polarization_ndc_of_alpha_not_mem_Icc
```

- **`checks.symbol`**: All 8 registered FQNs in `Papers/ElectrocatalysisHER_OER` remain unchanged from `SA-M1-A1-v1` (`32cb8005`), with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Only upstream watched dependency file(s) (`ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Electrochemistry/ButlerVolmer.lean`, `ChemPaperLib/SurfaceAndCatalysis/Simplex.lean`, `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean`) changed in `5909cfa1..a6f0e447`.
- **`checks.premises`**: Unchanged from `SA-M1-A1-v1`; this entry's own source, manuscript, and `formalization.yaml` entry were not edited in `5909cfa1..a6f0e447`.
- **`checks.strength`**: **Unresolved `needs_revision` retained verbatim** (`claude: verified_faithful`, `gpt: needs_revision`, `verdict: needs_revision`). This update refreshes `audited_commit` to `a6f0e447` solely because upstream core dependencies underwent Mathlib/Batteries linter and docstring formatting cleanup; all original `needs_revision` findings from `SA-M1-A1-v1` remain unfixed and are carried forward unchanged in the open revision queue.
- **`boundaries`**: Mean-field surface coverage simplex dynamics under Butler–Volmer potential coupling; the drive variable is dimensionless `u = −fη`. No transport, double-layer, or coverage-dependent lateral interactions beyond the VHT/4-step network. Current is in single-electron Faraday units. `OERKingAltman.lean` supplies the tree-weight steady-state machinery.
- **`evidence`**: Catalog entry `M1-A1` (`Non-Equilibrium Global Convergence and Monotonicity of HER/OER Electrocatalytic Microkinetics`, domain `Electrochemistry`, kind `paper`). Supersedes `SA-M1-A1-v1` (`32cb8005`) via upstream-dependency delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` (`ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Electrochemistry/ButlerVolmer.lean`, `ChemPaperLib/SurfaceAndCatalysis/Simplex.lean`, `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean`). Watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`), while the open `needs_revision` verdict remains excluded from the passing numerator. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ElectrocatalysisHER_OER.Statement \
  Papers.ElectrocatalysisHER_OER.vht_2d_equiv_1d Papers.ElectrocatalysisHER_OER.vht_existsUnique_ness_and_exp_convergence Papers.ElectrocatalysisHER_OER.vht_ness_nonzero_current_of_overpotential \
  Papers.ElectrocatalysisHER_OER.vht_no_wegscheider_zero_current_counterexample Papers.ElectrocatalysisHER_OER.vht_polarization_strictMono Papers.ElectrocatalysisHER_OER.oer_existsUnique_steady_and_exp_convergence \
  Papers.ElectrocatalysisHER_OER.oer_polarization_strictMono_of_alpha_mem_Icc Papers.ElectrocatalysisHER_OER.oer_polarization_ndc_of_alpha_not_mem_Icc
```

### SA-Conjecture-ElectrocatalysisGlobalLimits-v3


```yaml
record_id: SA-Conjecture-ElectrocatalysisGlobalLimits-v3
audit_kind: catalog_entry
entry_id: Conjecture-ElectrocatalysisGlobalLimits
module: Conjectures/ElectrocatalysisGlobalLimits
watched_files:
  - Conjectures/ElectrocatalysisGlobalLimits/Statement.lean
  - Conjectures/ElectrocatalysisGlobalLimits/Core.lean
  - Conjectures/ElectrocatalysisGlobalLimits/CompatOER.lean
  - Conjectures/ElectrocatalysisGlobalLimits/SabatierLSR.lean
  - Conjectures/ElectrocatalysisGlobalLimits/TafelNoGo.lean
  - Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean
  - Papers/ElectrocatalysisHER_OER/Defs.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - Conjectures/ElectrocatalysisGlobalLimits/DERIVATION.md
  - Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_intro.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_framework.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite3.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_implications.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_conclusion.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig3.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: current
supersedes: SA-Conjecture-ElectrocatalysisGlobalLimits-v2
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 51
audited_declarations:
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

- **`checks.symbol`**: Independent dual-blind delta verification over `5909cfa1..a6f0e447` confirms that all 51 registered FQNs in `Conjectures/ElectrocatalysisGlobalLimits` and all mathematical conclusions remain unchanged, with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **`checks.premises`**: Preserved from `SA-Conjecture-ElectrocatalysisGlobalLimits-v2` (`d3ab7113`); diffs across changed watched file(s) (`ChemPaperLib/Electrochemistry/ButlerVolmer.lean`) are confined to Mathlib/Batteries linter zeroing, five-point `## ModelAssumptions` docstring completion/formatting, and non-weakening redundant-typeclass cleanup.
- **`checks.strength`**: Dual-blind delta refresh maintains the `SA-Conjecture-ElectrocatalysisGlobalLimits-v2` verdicts verbatim (`claude: verified_with_caveats`, `gpt: verified_with_caveats`, joint `verdict: verified_with_caveats`), with zero semantic regression across `5909cfa1..a6f0e447`.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: frozen mass-action and Butler–Volmer kinetic models without transport or double-layer effects; `thm3a_co2rr_unique_positive_steady_state` proves steady-state uniqueness without dynamical global convergence; `thm3b_co2rr_selectivity_eps_tight` proves `ε`-tightness rather than finite-parameter attainment.
- **`evidence`**: Catalog entry `Conjecture-ElectrocatalysisGlobalLimits` (`Strict global kinetic-thermodynamic limits in nonequilibrium multi-step electrocatalysis`, domain `Electrochemistry`, kind `conjecture`). Supersedes `SA-Conjecture-ElectrocatalysisGlobalLimits-v2` (`d3ab7113`) via independent dual-blind delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` covering `ChemPaperLib/Electrochemistry/ButlerVolmer.lean`. The `standard_only` axiom profile and `verified_declarations` alignment remain certified on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7`; watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.ElectrocatalysisGlobalLimits.Statement \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1 Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

### SA-Conjecture-CatalysisHopf-ERK-v3


```yaml
record_id: SA-Conjecture-CatalysisHopf-ERK-v3
audit_kind: catalog_entry
entry_id: Conjecture-CatalysisHopf-ERK
module: Conjectures/CatalysisHopfERK
watched_files:
  - Conjectures/CatalysisHopfERK/ERK/CurveDifferentiation.lean
  - Conjectures/CatalysisHopfERK/ERK/Defs.lean
  - Conjectures/CatalysisHopfERK/ERK/Degree.lean
  - Conjectures/CatalysisHopfERK/ERK/Elimination.lean
  - Conjectures/CatalysisHopfERK/ERK/Frames.lean
  - Conjectures/CatalysisHopfERK/ERK/FullPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/FullStability.lean
  - Conjectures/CatalysisHopfERK/ERK/Gershgorin.lean
  - Conjectures/CatalysisHopfERK/ERK/IntervalMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/Jacobian.lean
  - Conjectures/CatalysisHopfERK/ERK/JacobianEntries.lean
  - Conjectures/CatalysisHopfERK/ERK/KineticMinor.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroStability.lean
  - Conjectures/CatalysisHopfERK/ERK/NegativeBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Nonphysical.lean
  - Conjectures/CatalysisHopfERK/ERK/ODE.lean
  - Conjectures/CatalysisHopfERK/ERK/PhysicalBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Quadratic.lean
  - Conjectures/CatalysisHopfERK/ERK/Reduction.lean
  - Conjectures/CatalysisHopfERK/ERK/RootIntervals.lean
  - Conjectures/CatalysisHopfERK/ERK/Sharpness.lean
  - Conjectures/CatalysisHopfERK/ERK/Slope.lean
  - Conjectures/CatalysisHopfERK/ERK/StabilitySign.lean
  - Conjectures/CatalysisHopfERK/ERK/StableCount.lean
  - Conjectures/CatalysisHopfERK/ERK/StableWitnesses.lean
  - Conjectures/CatalysisHopfERK/ERK/Statement.lean
  - Conjectures/CatalysisHopfERK/ERK/Stoichiometry.lean
  - Conjectures/CatalysisHopfERK/ERK/Tangents.lean
  - Conjectures/CatalysisHopfERK/ERK/UpperBound.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessFull.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessKonZero.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Certificates.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Counterexamples.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Crossing.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Defs.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Exclusions.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Hurwitz.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Minimality.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4MinimalRank2.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Simultaneous.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/NetLVReverseBimolecular.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/PlanarNetworks.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Spectral.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Statement.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/TwoSpeciesBoundary.lean
  - Conjectures/CatalysisHopfERK/Main.lean
  - Conjectures/CatalysisHopfERK/scripts/feliu_kaihnsa/Exclusions.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - Conjectures/CatalysisHopfERK/DERIVATION.md
  - Conjectures/CatalysisHopfERK/README.md
  - Conjectures/CatalysisHopfERK/paper/fig_kinase_curve.tex
  - Conjectures/CatalysisHopfERK/paper/fig_network.tex
  - Conjectures/CatalysisHopfERK/paper/main.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_left.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_right.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero_eigen.tex
  - Conjectures/CatalysisHopfERK/paper/tab_steady.tex
  - Conjectures/CatalysisHopfERK/paper/tab_summary.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: current
supersedes: SA-Conjecture-CatalysisHopf-ERK-v2
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 102
audited_declarations:
  - CatalysisHopfERK.ERK.erkFull_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10
  - CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
  - CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
  - CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed
  - CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero
  - CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

- **`checks.symbol`**: Independent dual-blind delta verification over `5909cfa1..a6f0e447` confirms that all 102 registered FQNs in `Conjectures/CatalysisHopfERK` and all mathematical conclusions remain unchanged, with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **`checks.premises`**: Preserved from `SA-Conjecture-CatalysisHopf-ERK-v2` (`d3ab7113`); diffs across changed watched file(s) (`ChemPaperLib/Kinetics/MassAction.lean`, `ChemPaperLib/Kinetics/Network.lean`) are confined to Mathlib/Batteries linter zeroing, five-point `## ModelAssumptions` docstring completion/formatting, and non-weakening redundant-typeclass cleanup.
- **`checks.strength`**: Dual-blind delta refresh maintains the `SA-Conjecture-CatalysisHopf-ERK-v2` verdicts verbatim (`claude: verified_with_caveats`, `gpt: verified_with_caveats`, joint `verdict: verified_with_caveats`), with zero semantic regression across `5909cfa1..a6f0e447`.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: `HasSimpleHopfCrossing` certifies local spectral transversality only (limit-cycle existence requires invoking the classical Hopf bifurcation theorem); `netLV` certifies a purely imaginary eigenvalue pair only; the exact unstable-eigenvalue count at the two ERK saddles and numerical search workflows lie outside the 8 registered ERK Lean theorems.
- **`evidence`**: Catalog entry `Conjecture-CatalysisHopf-ERK` (`Catalytic reverse-step deletion counterexamples to the Feliu-Kaihnsa Hopf conjecture and sharp ERK steady-state bounds`, domain `Kinetics`, kind `conjecture`). Supersedes `SA-Conjecture-CatalysisHopf-ERK-v2` (`d3ab7113`) via independent dual-blind delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` covering `ChemPaperLib/Kinetics/MassAction.lean`, `ChemPaperLib/Kinetics/Network.lean`. The `standard_only` axiom profile and `verified_declarations` alignment remain certified on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7`; watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria \
  CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10 CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Certificates \
  CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement \
  CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

### SA-M1-B1-v2


```yaml
record_id: SA-M1-B1-v2
audit_kind: catalog_entry
entry_id: M1-B1
module: Papers/DeficiencyTheory
watched_files:
  - Papers/DeficiencyTheory/Birch.lean
  - Papers/DeficiencyTheory/D1TAssembly.lean
  - Papers/DeficiencyTheory/D1TGluing.lean
  - Papers/DeficiencyTheory/D1TSignCompatibility.lean
  - Papers/DeficiencyTheory/D1TSingleLinkage.lean
  - Papers/DeficiencyTheory/DZTAssembly.lean
  - Papers/DeficiencyTheory/DZTNoPosEq.lean
  - Papers/DeficiencyTheory/DZTStability.lean
  - Papers/DeficiencyTheory/Defs.lean
  - Papers/DeficiencyTheory/DirectedLaplacian.lean
  - Papers/DeficiencyTheory/README.md
  - Papers/DeficiencyTheory/README.zh-CN.md
  - Papers/DeficiencyTheory/Statement.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: current
supersedes: SA-M1-B1-v1
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
  - Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posEquilibrium
  - Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posPeriodic
  - Papers.DeficiencyTheory.dzt_weaklyReversible_existsUnique_complexBalanced
  - Papers.DeficiencyTheory.dzt_weaklyReversible_locallyAsymptoticallyStable
  - Papers.DeficiencyTheory.dzt_weaklyReversible_no_nonconstant_posPeriodic
  - Papers.DeficiencyTheory.d1t_existsUnique_of_exists_posEquilibrium
  - Papers.DeficiencyTheory.d1t_atMostOne_posEquilibrium
  - Papers.DeficiencyTheory.d1t_weaklyReversible_existsUnique
```

- **`checks.symbol`**: Independent dual-blind delta verification over `5909cfa1..a6f0e447` confirms that all 8 registered FQNs in `Papers/DeficiencyTheory` and all mathematical conclusions remain unchanged, with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **`checks.premises`**: Preserved from `SA-M1-B1-v1` (`32cb8005`); diffs across changed watched file(s) (`ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Kinetics/MassAction.lean`, `ChemPaperLib/Kinetics/Network.lean`) are confined to Mathlib/Batteries linter zeroing, five-point `## ModelAssumptions` docstring completion/formatting, and non-weakening redundant-typeclass cleanup.
- **`checks.strength`**: Dual-blind delta refresh maintains the `SA-M1-B1-v1` verdicts verbatim (`claude: verified_faithful`, `gpt: verified_faithful`, joint `verdict: verified_faithful`), with zero semantic regression across `5909cfa1..a6f0e447`.
- **`boundaries`**: Isothermal mass-action only; non-isothermal reactors are explicitly out of scope (`README.md:65–67`). Results are combinatorial-structure + rate-positivity statements, no thermodynamic premise. Parallel reaction channels may carry independent positive rates. `deficiency` and `DeficiencyOneHypotheses` are computed from the Core library's complex/incidence maps, whose own faithfulness is covered by the `M1-Network`/`M1-MassAction`/`M1-Flow` core records.
- **`evidence`**: Catalog entry `M1-B1` (`Feinberg Deficiency Zero and Deficiency One Theorems`, domain `Kinetics`, kind `paper`). Supersedes `SA-M1-B1-v1` (`32cb8005`) via independent dual-blind delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` covering `ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Kinetics/MassAction.lean`, `ChemPaperLib/Kinetics/Network.lean`. The `standard_only` axiom profile and `verified_declarations` alignment remain certified on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7`; watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.DeficiencyTheory.Statement \
  Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posEquilibrium Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posPeriodic Papers.DeficiencyTheory.dzt_weaklyReversible_existsUnique_complexBalanced \
  Papers.DeficiencyTheory.dzt_weaklyReversible_locallyAsymptoticallyStable Papers.DeficiencyTheory.dzt_weaklyReversible_no_nonconstant_posPeriodic Papers.DeficiencyTheory.d1t_existsUnique_of_exists_posEquilibrium \
  Papers.DeficiencyTheory.d1t_atMostOne_posEquilibrium Papers.DeficiencyTheory.d1t_weaklyReversible_existsUnique
```

### SA-M1-B2-v2


```yaml
record_id: SA-M1-B2-v2
audit_kind: catalog_entry
entry_id: M1-B2
module: Papers/ComplexBalancedGAC
watched_files:
  - Papers/ComplexBalancedGAC/AndersonPersistence.lean
  - Papers/ComplexBalancedGAC/BalancedFlux.lean
  - Papers/ComplexBalancedGAC/BoundedSpeedDescent.lean
  - Papers/ComplexBalancedGAC/ComparatorAdapter.lean
  - Papers/ComplexBalancedGAC/Defs.lean
  - Papers/ComplexBalancedGAC/EntropyDissipation.lean
  - Papers/ComplexBalancedGAC/GeneralGAC.lean
  - Papers/ComplexBalancedGAC/MassActionODE.lean
  - Papers/ComplexBalancedGAC/NetworkNormalization.lean
  - Papers/ComplexBalancedGAC/PersistenceTransport.lean
  - Papers/ComplexBalancedGAC/PositiveEquilibria.lean
  - Papers/ComplexBalancedGAC/README.md
  - Papers/ComplexBalancedGAC/README.zh-CN.md
  - Papers/ComplexBalancedGAC/SingleLinkageGAC.lean
  - Papers/ComplexBalancedGAC/Statement.lean
  - Papers/ComplexBalancedGAC/StoichiometricClass.lean
  - Papers/ComplexBalancedGAC/TopTier.lean
  - Papers/ComplexBalancedGAC/WiufBoundaryFiniteness.lean
  - Papers/ComplexBalancedGAC/WiufChetaevInequalities.lean
  - Papers/ComplexBalancedGAC/WiufClassCoercivity.lean
  - Papers/ComplexBalancedGAC/WiufExclusion.lean
  - Papers/ComplexBalancedGAC/WiufFrozenBalance.lean
  - Papers/ComplexBalancedGAC/WiufMainTheorem.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ComparatorChallenges/ComplexBalancedGAC.lean
  - Conjectures/ComplexBalancedGAC.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/BoundedPersistence.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: current
supersedes: SA-M1-B2-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 4
audited_declarations:
  - Papers.ComplexBalancedGAC.single_linkage_complex_balanced_gac
  - Papers.ComplexBalancedGAC.wiuf_2026_complex_balanced_gac
  - Papers.ComplexBalancedGAC.wiuf_2026_local_boundary_exclusion
  - Papers.ComplexBalancedGAC.general_complex_balanced_gac
```

- **`checks.symbol`**: Independent dual-blind delta verification over `5909cfa1..a6f0e447` confirms that all 4 registered FQNs in `Papers/ComplexBalancedGAC` and all mathematical conclusions remain unchanged, with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **`checks.premises`**: Preserved from `SA-M1-B2-v1` (`32cb8005`); diffs across changed watched file(s) (`ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Kinetics/MassAction.lean`) are confined to Mathlib/Batteries linter zeroing, five-point `## ModelAssumptions` docstring completion/formatting, and non-weakening redundant-typeclass cleanup.
- **`checks.strength`**: Dual-blind delta refresh maintains the `SA-M1-B2-v1` verdicts verbatim (`claude: verified_with_caveats`, `gpt: verified_with_caveats`, joint `verdict: verified_with_caveats`), with zero semantic regression across `5909cfa1..a6f0e447`.
- **`boundaries`**: Finite mass-action networks. The three GAC theorems have distinct hypothesis sets and are explicitly **not** a single result at increasing strength (`README.md:33–38`). `marpaia/crnt-lean` is acknowledged as independent prior art and is **not** depended on or audited. Regimes outside the stated hypotheses are separate generalization problems, not unproved cases (`README.md:75–77`).
- **`evidence`**: Catalog entry `M1-B2` (`Complex-Balanced Global Attractor Conjecture`, domain `Kinetics`, kind `paper`). Supersedes `SA-M1-B2-v1` (`32cb8005`) via independent dual-blind delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` covering `ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Kinetics/MassAction.lean`. The `standard_only` axiom profile and `verified_declarations` alignment remain certified on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7`; watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ComplexBalancedGAC.Statement Papers.ComplexBalancedGAC.single_linkage_complex_balanced_gac Papers.ComplexBalancedGAC.wiuf_2026_complex_balanced_gac Papers.ComplexBalancedGAC.wiuf_2026_local_boundary_exclusion Papers.ComplexBalancedGAC.general_complex_balanced_gac
```

### SA-M1-A2-v2


```yaml
record_id: SA-M1-A2-v2
audit_kind: catalog_entry
entry_id: M1-A2
module: Papers/FrumkinMultistationarity
watched_files:
  - Papers/FrumkinMultistationarity/Bifurcation.lean
  - Papers/FrumkinMultistationarity/Defs.lean
  - Papers/FrumkinMultistationarity/Monostability.lean
  - Papers/FrumkinMultistationarity/README.md
  - Papers/FrumkinMultistationarity/README.zh-CN.md
  - Papers/FrumkinMultistationarity/Statement.lean
  - Papers/FrumkinMultistationarity/WitnessA6Eta0.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/SurfaceAndCatalysis/Simplex.lean
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: current
supersedes: SA-M1-A2-v1
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 11
audited_declarations:
  - Papers.FrumkinMultistationarity.frumkin_monostable_iff
  - Papers.FrumkinMultistationarity.frumkin_network_global_convergence
  - Papers.FrumkinMultistationarity.twoIntermJac_is_derivative
  - Papers.FrumkinMultistationarity.twoInterm_cycle_affinity
  - Papers.FrumkinMultistationarity.twoInterm_network_identification
  - Papers.FrumkinMultistationarity.twoInterm_matrix_threshold
  - Papers.FrumkinMultistationarity.twoInterm_steady_state_iff
  - Papers.FrumkinMultistationarity.twoInterm_monostable_of_le_four
  - Papers.FrumkinMultistationarity.twoInterm_global_convergence_of_le_four
  - Papers.FrumkinMultistationarity.twoInterm_tristable_window_of_gt_four
  - Papers.FrumkinMultistationarity.twoInterm_witness_a6_eta0
```

- **`checks.symbol`**: Independent dual-blind delta verification over `5909cfa1..a6f0e447` confirms that all 11 registered FQNs in `Papers/FrumkinMultistationarity` and all mathematical conclusions remain unchanged, with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **`checks.premises`**: Preserved from `SA-M1-A2-v1` (`32cb8005`); diffs across changed watched file(s) (`ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/SurfaceAndCatalysis/Simplex.lean`, `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean`) are confined to Mathlib/Batteries linter zeroing, five-point `## ModelAssumptions` docstring completion/formatting, and non-weakening redundant-typeclass cleanup.
- **`checks.strength`**: Dual-blind delta refresh maintains the `SA-M1-A2-v1` verdicts verbatim (`claude: verified_faithful`, `gpt: verified_faithful`, joint `verdict: verified_faithful`), with zero semantic regression across `5909cfa1..a6f0e447`.
- **`boundaries`**: Mean-field lateral interactions (symmetric `G`); reduced coverage simplex. The monostability predicate is sufficient, not necessary (the companion `M4-A5` notes `twoIntermG 1` is monostable despite a negative diagonal). Hysteresis-free conclusions hold under the matrix condition; multistationarity is demonstrated only for the two-intermediate family.
- **`evidence`**: Catalog entry `M1-A2` (`Global Stability and Multistationarity Thresholds for Frumkin/Temkin Lateral-Interaction Surface Networks`, domain `SurfaceAndCatalysis`, kind `paper`). Supersedes `SA-M1-A2-v1` (`32cb8005`) via independent dual-blind delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` covering `ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/SurfaceAndCatalysis/Simplex.lean`, `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean`. The `standard_only` axiom profile and `verified_declarations` alignment remain certified on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7`; watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.FrumkinMultistationarity.Statement \
  Papers.FrumkinMultistationarity.frumkin_monostable_iff Papers.FrumkinMultistationarity.frumkin_network_global_convergence Papers.FrumkinMultistationarity.twoIntermJac_is_derivative \
  Papers.FrumkinMultistationarity.twoInterm_cycle_affinity Papers.FrumkinMultistationarity.twoInterm_network_identification Papers.FrumkinMultistationarity.twoInterm_matrix_threshold \
  Papers.FrumkinMultistationarity.twoInterm_steady_state_iff Papers.FrumkinMultistationarity.twoInterm_monostable_of_le_four Papers.FrumkinMultistationarity.twoInterm_global_convergence_of_le_four \
  Papers.FrumkinMultistationarity.twoInterm_tristable_window_of_gt_four Papers.FrumkinMultistationarity.twoInterm_witness_a6_eta0
```

### SA-M4-A5-v2


```yaml
record_id: SA-M4-A5-v2
audit_kind: catalog_entry
entry_id: M4-A5
module: Papers/NonIdealCRNT
watched_files:
  - Papers/NonIdealCRNT/Counterexample.lean
  - Papers/NonIdealCRNT/Defs.lean
  - Papers/NonIdealCRNT/FrumkinBridge.lean
  - Papers/NonIdealCRNT/GeneralizedLyapunov.lean
  - Papers/NonIdealCRNT/README.md
  - Papers/NonIdealCRNT/README.zh-CN.md
  - Papers/NonIdealCRNT/Statement.lean
  - Papers/NonIdealCRNT/Uniqueness.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - Papers/ComplexBalancedGAC/EntropyDissipation.lean
  - Papers/ComplexBalancedGAC/Statement.lean
  - Papers/FrumkinMultistationarity/Defs.lean
  - Papers/FrumkinMultistationarity/Monostability.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: current
supersedes: SA-M4-A5-v1
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 24
audited_declarations:
  - Papers.NonIdealCRNT.nonIdealActivity_zero
  - Papers.NonIdealCRNT.isNonIdealComplexBalanced_zero_iff
  - Papers.NonIdealCRNT.nonIdealVF_zero
  - Papers.NonIdealCRNT.nonIdeal_reduces_to_ideal_gac
  - Papers.NonIdealCRNT.interQuad_nonneg
  - Papers.NonIdealCRNT.hornJacksonTerm_nonneg
  - Papers.NonIdealCRNT.hornJacksonTerm_eq_zero_iff
  - Papers.NonIdealCRNT.hornJacksonEnergy_eq_zero_iff
  - Papers.NonIdealCRNT.generalizedFreeEnergy_nonneg
  - Papers.NonIdealCRNT.generalizedFreeEnergy_eq_zero_iff
  - Papers.NonIdealCRNT.activityRatio_pos
  - Papers.NonIdealCRNT.log_activityRatio_eq
  - Papers.NonIdealCRNT.generalizedFreeEnergy_line
  - Papers.NonIdealCRNT.laplacian_eq_inflow_sub_outflow
  - Papers.NonIdealCRNT.dissipation_hasDerivAt
  - Papers.NonIdealCRNT.dissipation_hasDerivWithinAt_zero
  - Papers.NonIdealCRNT.dissipation_nonpos
  - Papers.NonIdealCRNT.dissipation_eq_zero_iff
  - Papers.NonIdealCRNT.nonIdealComplexBalanced_unique_pos
  - Papers.NonIdealCRNT.nonIdealBalanced_witness_identity
  - Papers.NonIdealCRNT.frumkinMonostableMatrix_of_psd
  - Papers.NonIdealCRNT.curvature_twoInterm_dir
  - Papers.NonIdealCRNT.curvature_twoInterm_dir_neg_iff
  - Papers.NonIdealCRNT.nonWR_posEquilibrium_not_persistent
```

- **`checks.symbol`**: Independent dual-blind delta verification over `5909cfa1..a6f0e447` confirms that all 24 registered FQNs in `Papers/NonIdealCRNT` and all mathematical conclusions remain unchanged, with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **`checks.premises`**: Preserved from `SA-M4-A5-v1` (`32cb8005`); diffs across changed watched file(s) (`ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Kinetics/MassAction.lean`) are confined to Mathlib/Batteries linter zeroing, five-point `## ModelAssumptions` docstring completion/formatting, and non-weakening redundant-typeclass cleanup.
- **`checks.strength`**: Dual-blind delta refresh maintains the `SA-M4-A5-v1` verdicts verbatim (`claude: verified_faithful`, `gpt: verified_faithful`, joint `verdict: verified_faithful`), with zero semantic regression across `5909cfa1..a6f0e447`.
- **`boundaries`**: Mean-field interaction matrix `G` (constant, composition-independent); thermodynamic loop-law filtering and composition-dependent `G` out of scope. Because `nonIdeal_reduces_to_ideal_gac` reuses `Papers.ComplexBalancedGAC` at `G = 0`, that single theorem inherits the vendored-persistence external boundary documented in `SA-M1-B2-v1`; the other 23 declarations are self-contained analytic/algebraic results. Statement file hash-locked in `scripts/statement_hashes.json`.
- **`evidence`**: Catalog entry `M4-A5` (`Generalized Horn-Jackson dissipation and uniqueness for non-ideal complex-balanced networks`, domain `Kinetics`, kind `paper`). Supersedes `SA-M4-A5-v1` (`32cb8005`) via independent dual-blind delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` covering `ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Kinetics/MassAction.lean`. The `standard_only` axiom profile and `verified_declarations` alignment remain certified on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7`; watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.NonIdealCRNT.Statement \
  Papers.NonIdealCRNT.nonIdealActivity_zero Papers.NonIdealCRNT.isNonIdealComplexBalanced_zero_iff Papers.NonIdealCRNT.nonIdealVF_zero \
  Papers.NonIdealCRNT.nonIdeal_reduces_to_ideal_gac Papers.NonIdealCRNT.interQuad_nonneg Papers.NonIdealCRNT.hornJacksonTerm_nonneg \
  Papers.NonIdealCRNT.hornJacksonTerm_eq_zero_iff Papers.NonIdealCRNT.hornJacksonEnergy_eq_zero_iff Papers.NonIdealCRNT.generalizedFreeEnergy_nonneg \
  Papers.NonIdealCRNT.generalizedFreeEnergy_eq_zero_iff Papers.NonIdealCRNT.activityRatio_pos Papers.NonIdealCRNT.log_activityRatio_eq \
  Papers.NonIdealCRNT.generalizedFreeEnergy_line Papers.NonIdealCRNT.laplacian_eq_inflow_sub_outflow Papers.NonIdealCRNT.dissipation_hasDerivAt \
  Papers.NonIdealCRNT.dissipation_hasDerivWithinAt_zero Papers.NonIdealCRNT.dissipation_nonpos Papers.NonIdealCRNT.dissipation_eq_zero_iff \
  Papers.NonIdealCRNT.nonIdealComplexBalanced_unique_pos Papers.NonIdealCRNT.nonIdealBalanced_witness_identity Papers.NonIdealCRNT.frumkinMonostableMatrix_of_psd \
  Papers.NonIdealCRNT.curvature_twoInterm_dir Papers.NonIdealCRNT.curvature_twoInterm_dir_neg_iff Papers.NonIdealCRNT.nonWR_posEquilibrium_not_persistent
```

### SA-M4-A6-v2


```yaml
record_id: SA-M4-A6-v2
audit_kind: catalog_entry
entry_id: M4-A6
module: Papers/NH3SynthesisMechanisms
watched_files:
  - Papers/NH3SynthesisMechanisms/Common.lean
  - Papers/NH3SynthesisMechanisms/ElectroLiSEI.lean
  - Papers/NH3SynthesisMechanisms/FalsificationKernel.lean
  - Papers/NH3SynthesisMechanisms/FrumkinTemkin.lean
  - Papers/NH3SynthesisMechanisms/MvKDegeneracy.lean
  - Papers/NH3SynthesisMechanisms/README.md
  - Papers/NH3SynthesisMechanisms/Statement.lean
  - Papers/NH3SynthesisMechanisms/VolcanoDecoupling.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - ChemPaperLib/Electrochemistry/NernstEquation.lean
  - ChemPaperLib/Kinetics/ArrheniusLaw.lean
  - ChemPaperLib/OrganicAndInorganic/KineticIsotopeEffect.lean
  - ChemPaperLib/SurfaceAndCatalysis/FowlerGuggenheim.lean
  - ChemPaperLib/SurfaceAndCatalysis/MarsVanKrevelen.lean
  - ChemPaperLib/SurfaceAndCatalysis/Simplex.lean
  - ChemPaperLib/SurfaceAndCatalysis/TemkinIsotherm.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: current
supersedes: SA-M4-A6-v1
auditors:
  claude: verified_faithful
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 39
audited_declarations:
  - Papers.NH3SynthesisMechanisms.frumkin_equilibrium_exists_unique
  - Papers.NH3SynthesisMechanisms.frumkin_coverage_cap_iff
  - Papers.NH3SynthesisMechanisms.frumkin_strict_slope_and_log_deriv
  - Papers.NH3SynthesisMechanisms.frumkin_pure_dissoc_order_exact
  - Papers.NH3SynthesisMechanisms.frumkin_pure_dissoc_order_interval_bounds
  - Papers.NH3SynthesisMechanisms.frumkin_h_assisted_order_exact_and_ceiling
  - Papers.NH3SynthesisMechanisms.temkin_heterogeneous_pure_dissoc_order_neg
  - Papers.NH3SynthesisMechanisms.single_site_volcano_ceiling
  - Papers.NH3SynthesisMechanisms.electrochemical_che_overpotential_floor
  - Papers.NH3SynthesisMechanisms.bifunctional_minimax_and_breakthrough_iff
  - Papers.NH3SynthesisMechanisms.bifunctional_tof_general_comparison
  - Papers.NH3SynthesisMechanisms.bifunctional_tof_beats_sabatier_peak_symmetric
  - Papers.NH3SynthesisMechanisms.mvk_vacancy_equilibrium_orders
  - Papers.NH3SynthesisMechanisms.mvk_order_elimination_invariant
  - Papers.NH3SynthesisMechanisms.mvk_m0_m1_matched_beta_gamma_gap
  - Papers.NH3SynthesisMechanisms.mvk_m0_shared_kv_identity
  - Papers.NH3SynthesisMechanisms.mvk_prereduced_transient_nier_separability
  - Papers.NH3SynthesisMechanisms.sei_fe_from_fluxes
  - Papers.NH3SynthesisMechanisms.aqueous_her_suppression_and_sei_threshold
  - Papers.NH3SynthesisMechanisms.loss_ratio_and_share_from_fluxes
  - Papers.NH3SynthesisMechanisms.loss_ratio_to_share
  - Papers.NH3SynthesisMechanisms.loss_share_to_ratio
  - Papers.NH3SynthesisMechanisms.li_sei_parasitic_fe_supremum
  - Papers.NH3SynthesisMechanisms.sei_ceiling_requires_vanishing_flux
  - Papers.NH3SynthesisMechanisms.sei_loss_disjoint_threshold
  - Papers.NH3SynthesisMechanisms.sei_six_percent_ratio_overlap
  - Papers.NH3SynthesisMechanisms.sei_critical_ratio_endpoint
  - Papers.NH3SynthesisMechanisms.sei_eight_percent_ratio_disjoint
  - Papers.NH3SynthesisMechanisms.lih_competing_branch_fe_ceiling
  - Papers.NH3SynthesisMechanisms.lih_fe_ceiling_strict_anti
  - Papers.NH3SynthesisMechanisms.underpotential_window_width
  - Papers.NH3SynthesisMechanisms.bulk_li0_vs_underpotential_alloy_separability
  - Papers.NH3SynthesisMechanisms.rat_disjoint_witness_sound
  - Papers.NH3SynthesisMechanisms.box_cover_contrapositive_falsification_linear
  - Papers.NH3SynthesisMechanisms.box_cover_contrapositive_falsification_log
  - Papers.NH3SynthesisMechanisms.robust_low_pressure_order_separation_bound
  - Papers.NH3SynthesisMechanisms.uniform_low_pressure_gap_iff
  - Papers.NH3SynthesisMechanisms.harmonic_ratio_realization
  - Papers.NH3SynthesisMechanisms.single_point_inverse_kie_unidentifiable_zpe
```

- **`checks.symbol`**: Independent dual-blind delta verification over `5909cfa1..a6f0e447` confirms that all 39 registered FQNs in `Papers/NH3SynthesisMechanisms` and all mathematical conclusions remain unchanged, with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **`checks.premises`**: Preserved from `SA-M4-A6-v1` (`32cb8005`); diffs across changed watched file(s) (`ChemPaperLib/Electrochemistry/ButlerVolmer.lean`, `ChemPaperLib/Electrochemistry/NernstEquation.lean`, `ChemPaperLib/Kinetics/ArrheniusLaw.lean`, `ChemPaperLib/OrganicAndInorganic/KineticIsotopeEffect.lean`, and 4 additional watched file(s)) are confined to Mathlib/Batteries linter zeroing, five-point `## ModelAssumptions` docstring completion/formatting, and non-weakening redundant-typeclass cleanup.
- **`checks.strength`**: Dual-blind delta refresh maintains the `SA-M4-A6-v1` verdicts verbatim (`claude: verified_faithful`, `gpt: verified_with_caveats`, joint `verdict: verified_with_caveats`), with zero semantic regression across `5909cfa1..a6f0e447`.
- **`boundaries`**: Mean-field Fowler–Guggenheim lateral interactions; continuous (not discrete) Temkin rank weight; one electron per CHE step; series kinetics with constant Arrhenius prefactors for TOF; fixed Butler–Volmer factors and adsorption constants as proton activity varies; single retained harmonic mode for zero-point isotope effects; algebraic FE at fixed proton activity. Commit-scope boundary: PR #71 additions (`Papers/NH3SynthesisMechanisms/README.zh-CN.md` and `paper/*`) were added after `32cb8005` and lie outside this `32cb8005` audit scope.
- **`evidence`**: Catalog entry `M4-A6` (`Ammonia Synthesis Mechanisms`, domain `SurfaceAndCatalysis`, kind `paper`). Supersedes `SA-M4-A6-v1` (`32cb8005`) via independent dual-blind delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` covering `ChemPaperLib/Electrochemistry/ButlerVolmer.lean`, `ChemPaperLib/Electrochemistry/NernstEquation.lean`, `ChemPaperLib/Kinetics/ArrheniusLaw.lean`, `ChemPaperLib/OrganicAndInorganic/KineticIsotopeEffect.lean`, and 4 additional watched file(s). The `standard_only` axiom profile and `verified_declarations` alignment remain certified on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7`; watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.NH3SynthesisMechanisms.Statement \
  Papers.NH3SynthesisMechanisms.frumkin_equilibrium_exists_unique Papers.NH3SynthesisMechanisms.frumkin_coverage_cap_iff Papers.NH3SynthesisMechanisms.frumkin_strict_slope_and_log_deriv \
  Papers.NH3SynthesisMechanisms.frumkin_pure_dissoc_order_exact Papers.NH3SynthesisMechanisms.frumkin_pure_dissoc_order_interval_bounds Papers.NH3SynthesisMechanisms.frumkin_h_assisted_order_exact_and_ceiling \
  Papers.NH3SynthesisMechanisms.temkin_heterogeneous_pure_dissoc_order_neg Papers.NH3SynthesisMechanisms.single_site_volcano_ceiling Papers.NH3SynthesisMechanisms.electrochemical_che_overpotential_floor \
  Papers.NH3SynthesisMechanisms.bifunctional_minimax_and_breakthrough_iff Papers.NH3SynthesisMechanisms.bifunctional_tof_general_comparison Papers.NH3SynthesisMechanisms.bifunctional_tof_beats_sabatier_peak_symmetric \
  Papers.NH3SynthesisMechanisms.mvk_vacancy_equilibrium_orders Papers.NH3SynthesisMechanisms.mvk_order_elimination_invariant Papers.NH3SynthesisMechanisms.mvk_m0_m1_matched_beta_gamma_gap \
  Papers.NH3SynthesisMechanisms.mvk_m0_shared_kv_identity Papers.NH3SynthesisMechanisms.mvk_prereduced_transient_nier_separability Papers.NH3SynthesisMechanisms.sei_fe_from_fluxes \
  Papers.NH3SynthesisMechanisms.aqueous_her_suppression_and_sei_threshold Papers.NH3SynthesisMechanisms.loss_ratio_and_share_from_fluxes Papers.NH3SynthesisMechanisms.loss_ratio_to_share \
  Papers.NH3SynthesisMechanisms.loss_share_to_ratio Papers.NH3SynthesisMechanisms.li_sei_parasitic_fe_supremum Papers.NH3SynthesisMechanisms.sei_ceiling_requires_vanishing_flux \
  Papers.NH3SynthesisMechanisms.sei_loss_disjoint_threshold Papers.NH3SynthesisMechanisms.sei_six_percent_ratio_overlap Papers.NH3SynthesisMechanisms.sei_critical_ratio_endpoint \
  Papers.NH3SynthesisMechanisms.sei_eight_percent_ratio_disjoint Papers.NH3SynthesisMechanisms.lih_competing_branch_fe_ceiling Papers.NH3SynthesisMechanisms.lih_fe_ceiling_strict_anti \
  Papers.NH3SynthesisMechanisms.underpotential_window_width Papers.NH3SynthesisMechanisms.bulk_li0_vs_underpotential_alloy_separability Papers.NH3SynthesisMechanisms.rat_disjoint_witness_sound \
  Papers.NH3SynthesisMechanisms.box_cover_contrapositive_falsification_linear Papers.NH3SynthesisMechanisms.box_cover_contrapositive_falsification_log Papers.NH3SynthesisMechanisms.robust_low_pressure_order_separation_bound \
  Papers.NH3SynthesisMechanisms.uniform_low_pressure_gap_iff Papers.NH3SynthesisMechanisms.harmonic_ratio_realization Papers.NH3SynthesisMechanisms.single_point_inverse_kie_unidentifiable_zpe
```

### SA-M1-GAC-Conjecture-v2


```yaml
record_id: SA-M1-GAC-Conjecture-v2
audit_kind: catalog_entry
entry_id: M1-GAC-Conjecture
module: Conjectures/ComplexBalancedGAC.lean
watched_files:
  - Conjectures/ComplexBalancedGAC.lean
  - Papers/ComplexBalancedGAC/ComparatorAdapter.lean
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ComparatorChallenges/ComplexBalancedGAC.lean
  - Papers/ComplexBalancedGAC/GeneralGAC.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: current
supersedes: SA-M1-GAC-Conjecture-v1
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 1
audited_declarations:
  - Papers.ComplexBalancedGAC.ComparatorAdapter.conjectures_complexBalancedGAC
```

- **`checks.symbol`**: Independent dual-blind delta verification over `5909cfa1..a6f0e447` confirms that all 1 registered FQNs in `Conjectures/ComplexBalancedGAC.lean` and all mathematical conclusions remain unchanged, with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **`checks.premises`**: Preserved from `SA-M1-GAC-Conjecture-v1` (`32cb8005`); diffs across changed watched file(s) (`ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Kinetics/MassAction.lean`) are confined to Mathlib/Batteries linter zeroing, five-point `## ModelAssumptions` docstring completion/formatting, and non-weakening redundant-typeclass cleanup.
- **`checks.strength`**: Dual-blind delta refresh maintains the `SA-M1-GAC-Conjecture-v1` verdicts verbatim (`claude: verified_with_caveats`, `gpt: verified_with_caveats`, joint `verdict: verified_with_caveats`), with zero semantic regression across `5909cfa1..a6f0e447`.
- **`boundaries`**: the registered proof's hard content lives in a **vendored third-party library** `GACPersistence` (`vendor/openai-math-persistence/lean/GAC/Persistence/`, lakefile `srcDir` remap, module root `GAC.Persistence.BoundedPersistence`). It is kernel-checked Lean (not an axiom), so it is inside the kernel boundary — but it is not re-derived or theorem-by-theorem audited in this repo. The proof is a standard Horn–Jackson/LaSalle bounded-speed-descent argument (`GeneralGAC.lean`) whose single non-trivial input is `persistent_solution` (`PersistenceTransport.lean:34`), which calls the vendored `GAC.Persistence.bounded_persistent_of_weaklyReversible`.
- **`evidence`**: Catalog entry `M1-GAC-Conjecture` (`Complex-balanced global attractor conjecture`, domain `Kinetics`, kind `conjecture`). Supersedes `SA-M1-GAC-Conjecture-v1` (`32cb8005`) via independent dual-blind delta refresh on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7` covering `ChemPaperLib/Dynamics/Flow.lean`, `ChemPaperLib/Kinetics/MassAction.lean`. The `standard_only` axiom profile and `verified_declarations` alignment remain certified on `a6f0e4470e54b9083764becb2a1c4a9040cddfb7`; watched-file diff `a6f0e447..a6f0e447` is empty (0 `stale`). Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ComplexBalancedGAC.ComparatorAdapter Papers.ComplexBalancedGAC.ComparatorAdapter.conjectures_complexBalancedGAC
```

### SA-Conjecture-CatalysisHopf-ERK-v4


```yaml
record_id: SA-Conjecture-CatalysisHopf-ERK-v4
audit_kind: catalog_entry
entry_id: Conjecture-CatalysisHopf-ERK
module: Conjectures/CatalysisHopfERK
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Conjectures/CatalysisHopfERK/DERIVATION.md
- Conjectures/CatalysisHopfERK/ERK/CurveDifferentiation.lean
- Conjectures/CatalysisHopfERK/ERK/Defs.lean
- Conjectures/CatalysisHopfERK/ERK/Degree.lean
- Conjectures/CatalysisHopfERK/ERK/Elimination.lean
- Conjectures/CatalysisHopfERK/ERK/Frames.lean
- Conjectures/CatalysisHopfERK/ERK/FullPolynomialMatrix.lean
- Conjectures/CatalysisHopfERK/ERK/FullStability.lean
- Conjectures/CatalysisHopfERK/ERK/Gershgorin.lean
- Conjectures/CatalysisHopfERK/ERK/IntervalMatrix.lean
- Conjectures/CatalysisHopfERK/ERK/Jacobian.lean
- Conjectures/CatalysisHopfERK/ERK/JacobianEntries.lean
- Conjectures/CatalysisHopfERK/ERK/KineticMinor.lean
- Conjectures/CatalysisHopfERK/ERK/KonZeroPolynomialMatrix.lean
- Conjectures/CatalysisHopfERK/ERK/KonZeroStability.lean
- Conjectures/CatalysisHopfERK/ERK/NegativeBranch.lean
- Conjectures/CatalysisHopfERK/ERK/Nonphysical.lean
- Conjectures/CatalysisHopfERK/ERK/ODE.lean
- Conjectures/CatalysisHopfERK/ERK/PhysicalBranch.lean
- Conjectures/CatalysisHopfERK/ERK/Quadratic.lean
- Conjectures/CatalysisHopfERK/ERK/Reduction.lean
- Conjectures/CatalysisHopfERK/ERK/RootIntervals.lean
- Conjectures/CatalysisHopfERK/ERK/Sharpness.lean
- Conjectures/CatalysisHopfERK/ERK/Slope.lean
- Conjectures/CatalysisHopfERK/ERK/StabilitySign.lean
- Conjectures/CatalysisHopfERK/ERK/StableCount.lean
- Conjectures/CatalysisHopfERK/ERK/StableWitnesses.lean
- Conjectures/CatalysisHopfERK/ERK/Statement.lean
- Conjectures/CatalysisHopfERK/ERK/Stoichiometry.lean
- Conjectures/CatalysisHopfERK/ERK/Tangents.lean
- Conjectures/CatalysisHopfERK/ERK/UpperBound.lean
- Conjectures/CatalysisHopfERK/ERK/WitnessFull.lean
- Conjectures/CatalysisHopfERK/ERK/WitnessKonZero.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Certificates.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Counterexamples.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Crossing.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Defs.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Exclusions.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Hurwitz.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Lyapunov.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Minimality.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Hopf.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Lyapunov.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4MinimalRank2.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Hopf.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Lyapunov.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Simultaneous.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/NetLVReverseBimolecular.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/PlanarNetworks.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Spectral.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/Statement.lean
- Conjectures/CatalysisHopfERK/FeliuKaihnsa/TwoSpeciesBoundary.lean
- Conjectures/CatalysisHopfERK/Main.lean
- Conjectures/CatalysisHopfERK/README.md
- Conjectures/CatalysisHopfERK/paper/fig_kinase_curve.tex
- Conjectures/CatalysisHopfERK/paper/fig_network.tex
- Conjectures/CatalysisHopfERK/paper/main.tex
- Conjectures/CatalysisHopfERK/paper/tab_eigen_left.tex
- Conjectures/CatalysisHopfERK/paper/tab_eigen_right.tex
- Conjectures/CatalysisHopfERK/paper/tab_konzero.tex
- Conjectures/CatalysisHopfERK/paper/tab_konzero_eigen.tex
- Conjectures/CatalysisHopfERK/paper/tab_steady.tex
- Conjectures/CatalysisHopfERK/paper/tab_summary.tex
- Conjectures/CatalysisHopfERK/scripts/feliu_kaihnsa/Exclusions.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-Conjecture-CatalysisHopf-ERK-v3
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 102
audited_declarations:
- CatalysisHopfERK.ERK.erkFull_five_posEquilibria
- CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria
- CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria
- CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria
- CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria
- CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria
- CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10
- CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
- CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply
- CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux
- CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich
- CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing
- CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing
- CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich
- CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive
- CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium
- CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct
- CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
- CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF
- CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed
- CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich
- CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov
- CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz
- CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov
- CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero
- CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular
- CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz
- CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz
- CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full
- CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted
- CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment
- CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment
- CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

### SA-Conjecture-ElectrocatalysisGlobalLimits-v4


```yaml
record_id: SA-Conjecture-ElectrocatalysisGlobalLimits-v4
audit_kind: catalog_entry
entry_id: Conjecture-ElectrocatalysisGlobalLimits
module: Conjectures/ElectrocatalysisGlobalLimits
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Conjectures/ElectrocatalysisGlobalLimits/CompatOER.lean
- Conjectures/ElectrocatalysisGlobalLimits/Core.lean
- Conjectures/ElectrocatalysisGlobalLimits/DERIVATION.md
- Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean
- Conjectures/ElectrocatalysisGlobalLimits/SabatierLSR.lean
- Conjectures/ElectrocatalysisGlobalLimits/Statement.lean
- Conjectures/ElectrocatalysisGlobalLimits/TafelNoGo.lean
- Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig1.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig2.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig3.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/sec_conclusion.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/sec_framework.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/sec_implications.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/sec_intro.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite1.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite2.tex
- Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite3.tex
- Papers/ElectrocatalysisHER_OER/Defs.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-Conjecture-ElectrocatalysisGlobalLimits-v3
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 51
audited_declarations:
- Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen
- Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff
- Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique
- Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp
- Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio
- Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom
- Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux
- Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity
- Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

### SA-Conjecture-Mohar-MedianEigenvalues-v3


```yaml
record_id: SA-Conjecture-Mohar-MedianEigenvalues-v3
audit_kind: catalog_entry
entry_id: Conjecture-Mohar-MedianEigenvalues
module: Conjectures/Mohar
watched_files:
- Conjectures/Mohar/D4/CertificateBounds.lean
- Conjectures/Mohar/D4/GraphMoments.lean
- Conjectures/Mohar/D4/Integrality.lean
- Conjectures/Mohar/D4/IntervalBounds.lean
- Conjectures/Mohar/D4/Main.lean
- Conjectures/Mohar/D4/Polynomials.lean
- Conjectures/Mohar/DERIVATION.md
- Conjectures/Mohar/Extensions/Conjecture62Extensions.lean
- Conjectures/Mohar/Extensions/Conjecture62Girth.lean
- Conjectures/Mohar/Extensions/Conjecture64Connected.lean
- Conjectures/Mohar/Extensions/Conjecture64Disproof.lean
- Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean
- Conjectures/Mohar/General/GraphMoments.lean
- Conjectures/Mohar/General/Integrality.lean
- Conjectures/Mohar/General/LargeD.lean
- Conjectures/Mohar/General/MoharAllD.lean
- Conjectures/Mohar/General/MoharTheorem.lean
- Conjectures/Mohar/General/Pilot6.lean
- Conjectures/Mohar/General/Pilot7.lean
- Conjectures/Mohar/General/ReflectiveArithmetic.lean
- Conjectures/Mohar/General/ReflectiveChecker.lean
- Conjectures/Mohar/General/ReflectivePolynomials.lean
- Conjectures/Mohar/General/SmallDegrees/D11.lean
- Conjectures/Mohar/General/SmallDegrees/D12.lean
- Conjectures/Mohar/General/SmallDegrees/D13.lean
- Conjectures/Mohar/General/SmallDegrees/D14.lean
- Conjectures/Mohar/General/SmallDegrees/D15.lean
- Conjectures/Mohar/General/SmallDegrees/D16.lean
- Conjectures/Mohar/General/SmallDegrees/D18.lean
- Conjectures/Mohar/General/SmallDegrees/D19.lean
- Conjectures/Mohar/General/SmallDegrees/D20.lean
- Conjectures/Mohar/General/SmallDegrees/D21.lean
- Conjectures/Mohar/General/SmallDegrees/D22.lean
- Conjectures/Mohar/General/SmallDegrees/D23.lean
- Conjectures/Mohar/General/SmallDegrees/D24.lean
- Conjectures/Mohar/General/SmallDegrees/D25.lean
- Conjectures/Mohar/General/SmallDegrees/D27.lean
- Conjectures/Mohar/General/SmallDegrees/D28.lean
- Conjectures/Mohar/General/SmallDegrees/D29.lean
- Conjectures/Mohar/General/SmallDegrees/D3.lean
- Conjectures/Mohar/General/SmallDegrees/D30.lean
- Conjectures/Mohar/General/SmallDegrees/D31.lean
- Conjectures/Mohar/General/SmallDegrees/D32.lean
- Conjectures/Mohar/General/SmallDegrees/D33.lean
- Conjectures/Mohar/General/SmallDegrees/D34.lean
- Conjectures/Mohar/General/SmallDegrees/D35.lean
- Conjectures/Mohar/General/SmallDegrees/D36.lean
- Conjectures/Mohar/General/SmallDegrees/D38.lean
- Conjectures/Mohar/General/SmallDegrees/D39.lean
- Conjectures/Mohar/General/SmallDegrees/D8.lean
- Conjectures/Mohar/General/SmallDegrees/D9.lean
- Conjectures/Mohar/General/SmallDegreesAll.lean
- Conjectures/Mohar/General/UpperAndSquare.lean
- Conjectures/Mohar/README.md
- Conjectures/Mohar/README.zh-CN.md
- Conjectures/Mohar/paper/main.tex
- lake-manifest.json
- lean-toolchain
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-Conjecture-Mohar-MedianEigenvalues-v2
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 64
audited_declarations:
- MoharD4.mohar_d4_neg_tail_lt_general
- MoharD4.mohar_d4_neg_tail_lt
- MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general
- MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
- MoharGeneral.mohar_neg_tail_lt
- MoharGeneral.mohar_lower_bound
- MoharGeneral.mohar_median_bounds
- MoharGeneral.mohar_median_abs_bounds
- MoharGeneral.mohar_median_abs_bounds_fin
- MoharGeneral.mohar_median_abs_bounds_ge_two
- MoharGeneral.mohar_median_abs_bounds_ge_two_fin
- MoharExtensions.petersenRook_degree_sum
- MoharExtensions.petersenRook_average_degree
- MoharExtensions.petersenRook_average_degree_range
- MoharExtensions.petersenRookVector_eigen
- MoharExtensions.petersenRookVector_independent
- MoharExtensions.petersenRook_card_eigenvalues_le_neg_two
- MoharExtensions.petersenRook_lower_median_le_neg_two
- MoharExtensions.conjecture64_disproved
- MoharExtensions.not_conjecture64
- MoharExtensions.connectedWitness_connected
- MoharExtensions.connectedWitness_degree_sum
- MoharExtensions.connectedWitness_average_degree
- MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two
- MoharExtensions.connectedWitness_lower_median_le_neg_two
- MoharExtensions.connectedWitness_lower_median_eq_neg_two
- MoharExtensions.conjecture64_connected_disproved
- MoharExtensions.not_conjecture64_connected
- MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces
- MoharExtensions.girth7_adjacency_moments
- MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths
- MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two
- MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
- MoharExtensions.card_eigenvalue_tail_add_finrank_le
- MoharExtensions.card_eigenvalue_tail_le_compl
- MoharExtensions.median_abs_le_of_principal_form
- MoharExtensions.lower_median_of_principal_form
- MoharExtensions.lower_median_ge_neg_one_of_induced_cliques
- MoharExtensions.median_abs_le_of_weighted_adjacency
- MoharExtensions.median_abs_le_sqrt_two_of_induced_paths
- MoharExtensions.block_tail_le_of_one_vector
- MoharExtensions.median_abs_le_of_independent_part_vector
- MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference
- MoharExtensions.cubic_adjacency_tail_counts
- MoharExtensions.edgeIncidence_mul_transpose
- MoharExtensions.edgeIncidence_transpose_mul
- MoharExtensions.lineGraph_median_abs_le_seven_fifths
- MoharExtensions.squareFree_regular_fourth_diag
- MoharExtensions.cubic_squareFree_fourth_trace
- MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths
- MoharExtensions.projectivePlanePolynomial_diagonal_zero
- MoharExtensions.projectivePlanePolynomial_indefinite
- MoharExtensions.degreeEight_moment_matching_tail_obstruction
- MoharExtensions.no_degreeEight_tail_majorant
- MoharGeneral.bruck_ryser_order_six
- MoharGeneral.not_hasProjectivePlane_six
- MoharGeneral.projectivePlane_spectral_defect
- MoharGeneral.mohar_non_pp_upper_gap
- MoharGeneral.mohar_non_pp_triangle_free_lower_gap
- MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap
- MoharGeneral.mohar_d7_upper_gap
- MoharGeneral.mohar_d7_triangle_free_lower_gap
- MoharGeneral.mohar_d11_upper_gap
- MoharGeneral.mohar_d11_triangle_free_lower_gap
```

### SA-M1-A1-v3


```yaml
record_id: SA-M1-A1-v3
audit_kind: catalog_entry
entry_id: M1-A1
module: Papers/ElectrocatalysisHER_OER
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Papers/ElectrocatalysisHER_OER/Defs.lean
- Papers/ElectrocatalysisHER_OER/HER.lean
- Papers/ElectrocatalysisHER_OER/OERConvergence.lean
- Papers/ElectrocatalysisHER_OER/OERKingAltman.lean
- Papers/ElectrocatalysisHER_OER/OERMonotonicity.lean
- Papers/ElectrocatalysisHER_OER/README.md
- Papers/ElectrocatalysisHER_OER/README.zh-CN.md
- Papers/ElectrocatalysisHER_OER/Statement.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-M1-A1-v2
auditors:
  claude: verified_faithful
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 8
audited_declarations:
- Papers.ElectrocatalysisHER_OER.vht_2d_equiv_1d
- Papers.ElectrocatalysisHER_OER.vht_existsUnique_ness_and_exp_convergence
- Papers.ElectrocatalysisHER_OER.vht_ness_nonzero_current_of_overpotential
- Papers.ElectrocatalysisHER_OER.vht_no_wegscheider_zero_current_counterexample
- Papers.ElectrocatalysisHER_OER.vht_polarization_strictMono
- Papers.ElectrocatalysisHER_OER.oer_existsUnique_steady_and_exp_convergence
- Papers.ElectrocatalysisHER_OER.oer_polarization_strictMono_of_alpha_mem_Icc
- Papers.ElectrocatalysisHER_OER.oer_polarization_ndc_of_alpha_not_mem_Icc
```

### SA-M1-A2-v3


```yaml
record_id: SA-M1-A2-v3
audit_kind: catalog_entry
entry_id: M1-A2
module: Papers/FrumkinMultistationarity
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Papers/FrumkinMultistationarity/Bifurcation.lean
- Papers/FrumkinMultistationarity/Defs.lean
- Papers/FrumkinMultistationarity/Monostability.lean
- Papers/FrumkinMultistationarity/README.md
- Papers/FrumkinMultistationarity/README.zh-CN.md
- Papers/FrumkinMultistationarity/Statement.lean
- Papers/FrumkinMultistationarity/WitnessA6Eta0.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-M1-A2-v2
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 11
audited_declarations:
- Papers.FrumkinMultistationarity.frumkin_monostable_iff
- Papers.FrumkinMultistationarity.frumkin_network_global_convergence
- Papers.FrumkinMultistationarity.twoIntermJac_is_derivative
- Papers.FrumkinMultistationarity.twoInterm_cycle_affinity
- Papers.FrumkinMultistationarity.twoInterm_network_identification
- Papers.FrumkinMultistationarity.twoInterm_matrix_threshold
- Papers.FrumkinMultistationarity.twoInterm_steady_state_iff
- Papers.FrumkinMultistationarity.twoInterm_monostable_of_le_four
- Papers.FrumkinMultistationarity.twoInterm_global_convergence_of_le_four
- Papers.FrumkinMultistationarity.twoInterm_tristable_window_of_gt_four
- Papers.FrumkinMultistationarity.twoInterm_witness_a6_eta0
```

### SA-M1-B1-v3


```yaml
record_id: SA-M1-B1-v3
audit_kind: catalog_entry
entry_id: M1-B1
module: Papers/DeficiencyTheory
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Papers/DeficiencyTheory/Birch.lean
- Papers/DeficiencyTheory/D1TAssembly.lean
- Papers/DeficiencyTheory/D1TGluing.lean
- Papers/DeficiencyTheory/D1TSignCompatibility.lean
- Papers/DeficiencyTheory/D1TSingleLinkage.lean
- Papers/DeficiencyTheory/DZTAssembly.lean
- Papers/DeficiencyTheory/DZTNoPosEq.lean
- Papers/DeficiencyTheory/DZTStability.lean
- Papers/DeficiencyTheory/Defs.lean
- Papers/DeficiencyTheory/DirectedLaplacian.lean
- Papers/DeficiencyTheory/README.md
- Papers/DeficiencyTheory/README.zh-CN.md
- Papers/DeficiencyTheory/Statement.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-M1-B1-v2
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
- Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posEquilibrium
- Papers.DeficiencyTheory.dzt_not_weaklyReversible_no_posPeriodic
- Papers.DeficiencyTheory.dzt_weaklyReversible_existsUnique_complexBalanced
- Papers.DeficiencyTheory.dzt_weaklyReversible_locallyAsymptoticallyStable
- Papers.DeficiencyTheory.dzt_weaklyReversible_no_nonconstant_posPeriodic
- Papers.DeficiencyTheory.d1t_existsUnique_of_exists_posEquilibrium
- Papers.DeficiencyTheory.d1t_atMostOne_posEquilibrium
- Papers.DeficiencyTheory.d1t_weaklyReversible_existsUnique
```

### SA-M1-B2-v3


```yaml
record_id: SA-M1-B2-v3
audit_kind: catalog_entry
entry_id: M1-B2
module: Papers/ComplexBalancedGAC
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- ComparatorChallenges/ComplexBalancedGAC.lean
- Conjectures/ComplexBalancedGAC.lean
- Papers/ComplexBalancedGAC/AndersonPersistence.lean
- Papers/ComplexBalancedGAC/BalancedFlux.lean
- Papers/ComplexBalancedGAC/BoundedSpeedDescent.lean
- Papers/ComplexBalancedGAC/ComparatorAdapter.lean
- Papers/ComplexBalancedGAC/Defs.lean
- Papers/ComplexBalancedGAC/EntropyDissipation.lean
- Papers/ComplexBalancedGAC/GeneralGAC.lean
- Papers/ComplexBalancedGAC/MassActionODE.lean
- Papers/ComplexBalancedGAC/NetworkNormalization.lean
- Papers/ComplexBalancedGAC/PersistenceTransport.lean
- Papers/ComplexBalancedGAC/PositiveEquilibria.lean
- Papers/ComplexBalancedGAC/README.md
- Papers/ComplexBalancedGAC/README.zh-CN.md
- Papers/ComplexBalancedGAC/SingleLinkageGAC.lean
- Papers/ComplexBalancedGAC/Statement.lean
- Papers/ComplexBalancedGAC/StoichiometricClass.lean
- Papers/ComplexBalancedGAC/TopTier.lean
- Papers/ComplexBalancedGAC/WiufBoundaryFiniteness.lean
- Papers/ComplexBalancedGAC/WiufChetaevInequalities.lean
- Papers/ComplexBalancedGAC/WiufClassCoercivity.lean
- Papers/ComplexBalancedGAC/WiufExclusion.lean
- Papers/ComplexBalancedGAC/WiufFrozenBalance.lean
- Papers/ComplexBalancedGAC/WiufMainTheorem.lean
- lake-manifest.json
- lean-toolchain
- vendor/openai-math-persistence/lean/GAC/Persistence/BoundedPersistence.lean
- vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-M1-B2-v2
auditors:
  claude: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 4
audited_declarations:
- Papers.ComplexBalancedGAC.single_linkage_complex_balanced_gac
- Papers.ComplexBalancedGAC.wiuf_2026_complex_balanced_gac
- Papers.ComplexBalancedGAC.wiuf_2026_local_boundary_exclusion
- Papers.ComplexBalancedGAC.general_complex_balanced_gac
```

### SA-M4-A4-v2


```yaml
record_id: SA-M4-A4-v2
audit_kind: catalog_entry
entry_id: M4-A4
module: Papers/ElectrocatalysisScalingWall
watched_files:
- Papers/ElectrocatalysisScalingWall/Defs.lean
- Papers/ElectrocatalysisScalingWall/README.md
- Papers/ElectrocatalysisScalingWall/README.zh-CN.md
- Papers/ElectrocatalysisScalingWall/ScalingWall.lean
- Papers/ElectrocatalysisScalingWall/Statement.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-M4-A4-v1
auditors:
  claude: verified_faithful
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 21
audited_declarations:
- Papers.ElectrocatalysisScalingWall.oerSteps_sum
- Papers.ElectrocatalysisScalingWall.oerScalingFamily_eq_oerSteps
- Papers.ElectrocatalysisScalingWall.oerScalingFamily_pairSum
- Papers.ElectrocatalysisScalingWall.oerScalingFamily_complementSum
- Papers.ElectrocatalysisScalingWall.pair_le_sup
- Papers.ElectrocatalysisScalingWall.inf_le_pair
- Papers.ElectrocatalysisScalingWall.oer_scaling_wall_lower
- Papers.ElectrocatalysisScalingWall.oer_overpotential_lower
- Papers.ElectrocatalysisScalingWall.orr_overpotential_lower
- Papers.ElectrocatalysisScalingWall.oer_sharp
- Papers.ElectrocatalysisScalingWall.orr_sharp
- Papers.ElectrocatalysisScalingWall.oer_wall_eq_iff
- Papers.ElectrocatalysisScalingWall.oer_wall_eq_iff_lower
- Papers.ElectrocatalysisScalingWall.oer_wall_value_3_2
- Papers.ElectrocatalysisScalingWall.oer_wall_zero_at_c_eq_two_U
- Papers.ElectrocatalysisScalingWall.wall_breaking_witness
- Papers.ElectrocatalysisScalingWall.flat_face_sup_iff
- Papers.ElectrocatalysisScalingWall.flat_face_overpotential_iff
- Papers.ElectrocatalysisScalingWall.chain_wall
- Papers.ElectrocatalysisScalingWall.chain_sharp
- Papers.ElectrocatalysisScalingWall.chain_card
```

### SA-M4-A5-v3


```yaml
record_id: SA-M4-A5-v3
audit_kind: catalog_entry
entry_id: M4-A5
module: Papers/NonIdealCRNT
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Papers/ComplexBalancedGAC/EntropyDissipation.lean
- Papers/ComplexBalancedGAC/Statement.lean
- Papers/FrumkinMultistationarity/Defs.lean
- Papers/FrumkinMultistationarity/Monostability.lean
- Papers/NonIdealCRNT/Counterexample.lean
- Papers/NonIdealCRNT/Defs.lean
- Papers/NonIdealCRNT/FrumkinBridge.lean
- Papers/NonIdealCRNT/GeneralizedLyapunov.lean
- Papers/NonIdealCRNT/README.md
- Papers/NonIdealCRNT/README.zh-CN.md
- Papers/NonIdealCRNT/Statement.lean
- Papers/NonIdealCRNT/Uniqueness.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51a94198b640658185770b8952a129af34107c2b
scope: delta_doc_link_relocation_refresh
derived_status: current
supersedes: SA-M4-A5-v2
auditors:
  claude: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 24
audited_declarations:
- Papers.NonIdealCRNT.nonIdealActivity_zero
- Papers.NonIdealCRNT.isNonIdealComplexBalanced_zero_iff
- Papers.NonIdealCRNT.nonIdealVF_zero
- Papers.NonIdealCRNT.nonIdeal_reduces_to_ideal_gac
- Papers.NonIdealCRNT.interQuad_nonneg
- Papers.NonIdealCRNT.hornJacksonTerm_nonneg
- Papers.NonIdealCRNT.hornJacksonTerm_eq_zero_iff
- Papers.NonIdealCRNT.hornJacksonEnergy_eq_zero_iff
- Papers.NonIdealCRNT.generalizedFreeEnergy_nonneg
- Papers.NonIdealCRNT.generalizedFreeEnergy_eq_zero_iff
- Papers.NonIdealCRNT.activityRatio_pos
- Papers.NonIdealCRNT.log_activityRatio_eq
- Papers.NonIdealCRNT.generalizedFreeEnergy_line
- Papers.NonIdealCRNT.laplacian_eq_inflow_sub_outflow
- Papers.NonIdealCRNT.dissipation_hasDerivAt
- Papers.NonIdealCRNT.dissipation_hasDerivWithinAt_zero
- Papers.NonIdealCRNT.dissipation_nonpos
- Papers.NonIdealCRNT.dissipation_eq_zero_iff
- Papers.NonIdealCRNT.nonIdealComplexBalanced_unique_pos
- Papers.NonIdealCRNT.nonIdealBalanced_witness_identity
- Papers.NonIdealCRNT.frumkinMonostableMatrix_of_psd
- Papers.NonIdealCRNT.curvature_twoInterm_dir
- Papers.NonIdealCRNT.curvature_twoInterm_dir_neg_iff
- Papers.NonIdealCRNT.nonWR_posEquilibrium_not_persistent
```

---

## Post-v0.5.0 Independent Dual-Blind Audits (`e026ef25`)

### SA-M4-A7-v1


```yaml
record_id: SA-M4-A7-v1
audit_kind: catalog_entry
entry_id: M4-A7
module: Papers/NH3SynthesisDeepTheory
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Papers/NH3SynthesisDeepTheory/CertifiedIntervalKernel.lean
- Papers/NH3SynthesisDeepTheory/Common.lean
- Papers/NH3SynthesisDeepTheory/DynamicInterfaceAndNonCHE.lean
- Papers/NH3SynthesisDeepTheory/MultiModeKIE.lean
- Papers/NH3SynthesisDeepTheory/NitrogenaseFeMoCo.lean
- Papers/NH3SynthesisDeepTheory/README.md
- Papers/NH3SynthesisDeepTheory/README.zh-CN.md
- Papers/NH3SynthesisDeepTheory/Statement.lean
- Papers/NH3SynthesisDeepTheory/SubsurfaceAndDynamicEnsemble.lean
- Papers/NH3SynthesisMechanisms/VolcanoDecoupling.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e026ef25f9dd85b5f789b6a0e67d4844372c9755
scope: full_registered_decls
derived_status: current
auditors:
  gemini: verified_with_caveats
  gpt: needs_revision
verdict: needs_revision
audited_declarations_count: 36
audited_declarations:
- Papers.NH3SynthesisDeepTheory.lt_mandatory_eight_electron_stoichiometry
- Papers.NH3SynthesisDeepTheory.lt_atp_coupling_floor
- Papers.NH3SynthesisDeepTheory.re_oa_thermodynamic_rescue
- Papers.NH3SynthesisDeepTheory.re_oa_h2_inhibition_monotone
- Papers.NH3SynthesisDeepTheory.re_oa_d2_hd_stoichiometry_bound
- Papers.NH3SynthesisDeepTheory.atp_conformational_ratchet_window
- Papers.NH3SynthesisDeepTheory.dynamic_sei_parabolic_flux_and_fe
- Papers.NH3SynthesisDeepTheory.finite_li_inventory_cumulative_fe_bound
- Papers.NH3SynthesisDeepTheory.non_che_stark_ph_weighted_shift
- Papers.NH3SynthesisDeepTheory.non_che_overpotential_common_mode_invariance
- Papers.NH3SynthesisDeepTheory.non_che_bounded_field_breakthrough_iff
- Papers.NH3SynthesisDeepTheory.hydride_imide_amide_stoichiometric_closure
- Papers.NH3SynthesisDeepTheory.chemical_looping_decoupling_window
- Papers.NH3SynthesisDeepTheory.alkali_promoter_work_function_barrier_shift
- Papers.NH3SynthesisDeepTheory.subsurface_steady_state_equilibrium_ratio
- Papers.NH3SynthesisDeepTheory.subsurface_steady_state_scale_invariance
- Papers.NH3SynthesisDeepTheory.subsurface_transient_initial_slope_and_dilution
- Papers.NH3SynthesisDeepTheory.dynamic_ensemble_apparent_ea_mean
- Papers.NH3SynthesisDeepTheory.dynamic_ensemble_non_arrhenius_convexity
- Papers.NH3SynthesisDeepTheory.dynamic_ensemble_temp_dependent_weight_shift
- Papers.NH3SynthesisDeepTheory.multimode_zpe_product_factorization
- Papers.NH3SynthesisDeepTheory.multimode_single_temp_unidentifiable
- Papers.NH3SynthesisDeepTheory.wigner_tunneling_strict_gt_one_and_limit
- Papers.NH3SynthesisDeepTheory.wigner_log_second_deriv_exact_and_domain
- Papers.NH3SynthesisDeepTheory.two_temperature_kie_linear_inversion
- Papers.NH3SynthesisDeepTheory.three_temperature_wigner_secant_separation
- Papers.NH3SynthesisDeepTheory.ratInterval_add_sound
- Papers.NH3SynthesisDeepTheory.ratInterval_sub_sound
- Papers.NH3SynthesisDeepTheory.ratInterval_mul_sound
- Papers.NH3SynthesisDeepTheory.ratInterval_inv_sound
- Papers.NH3SynthesisDeepTheory.ratInterval_pow_sound
- Papers.NH3SynthesisDeepTheory.rat_exp_taylor_enclosure_sound
- Papers.NH3SynthesisDeepTheory.krawczyk_1d_root_exists_unique
- Papers.NH3SynthesisDeepTheory.krawczyk_2d_normalized_contraction_sound
- Papers.NH3SynthesisDeepTheory.certTree_binary_split_cover_sound
- Papers.NH3SynthesisDeepTheory.joint_multi_observable_certTree_falsification
```

- **Reviewer A (`Gemini`, `verified_with_caveats`)**: Verified all 36 / 36 registered declarations in `Papers.NH3SynthesisDeepTheory.Statement` as mathematically sound, non-vacuous, and free of prohibited constructs (`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`implemented_by`/`@[extern]`/`@[csimp]`/`import all`), with exact SHA-256 `Statement.lean` hash-lock parity against `scripts/statement_hashes.json`. Non-blocking caveats: stale pre-`v0.5.0` namespace reference `ChemPaperLib.Foundations.Stoichiometry` in `Papers/NH3SynthesisDeepTheory/README.md:40` and `README.zh-CN.md:23` (code imports `Chemlib.Foundations.Stoichiometry`), four disclosed thin algebraic/logical statements (`chemical_looping_decoupling_window`, `re_oa_thermodynamic_rescue`, `atp_conformational_ratchet_window`, `re_oa_d2_hd_stoichiometry_bound`), omitted nonnegativity guards on auxiliary flux/charge variables (`rD₂`, `Qrec`), and reduced-model physical validity boundaries.
- **Reviewer B (`GPT`, `needs_revision`)**: Confirmed 36 / 36 declaration parity, non-vacuous witnesses, zero prohibited constructs, and matching statement hash lock, and raised two blocking physical-interpretation wording catches: (1) in `finite_li_inventory_cumulative_fe_bound`, `DynamicInterfaceAndNonCHE.lean:75` only assumes `Qrec ≤ (1 - h) * QN` (bounding the unrecovered hydrolysis fraction from below: `h ≤ 1 - Qrec/QN`), whereas `README.md:88` and `README.zh-CN.md:59` identify `h` as the actual unrecovered fraction; (2) the docstrings in `Statement.lean:125` and `DynamicInterfaceAndNonCHE.lean:358` assert inter-stage thermal/compression work accounting, whereas `chemical_looping_decoupling_window` proves `max_lt_iff` for two arbitrary functions (the bilingual READMEs already scope this accurately as a sign criterion).
- **Joint Verdict & Scope Boundary**: Conservative joint verdict **`needs_revision`** (preserved transparently without clearing until both wording catches are remediated and re-audited). The companion LaTeX manuscript under `Papers/NH3SynthesisDeepTheory/paper/` is outside this `v1` watched-file scope. `standard_only` axiom certification is enforced by repository CI on `audited_commit` (`e026ef25f9dd85b5f789b6a0e67d4844372c9755`).

---

## Post-v0.5.0 Independent Dual-Blind Re-Audits (`672c6ae9`)

### SA-M4-A7-v2


```yaml
record_id: SA-M4-A7-v2
audit_kind: catalog_entry
entry_id: M4-A7
module: Papers/NH3SynthesisDeepTheory
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Papers/NH3SynthesisDeepTheory/CertifiedIntervalKernel.lean
- Papers/NH3SynthesisDeepTheory/Common.lean
- Papers/NH3SynthesisDeepTheory/DynamicInterfaceAndNonCHE.lean
- Papers/NH3SynthesisDeepTheory/MultiModeKIE.lean
- Papers/NH3SynthesisDeepTheory/NitrogenaseFeMoCo.lean
- Papers/NH3SynthesisDeepTheory/README.md
- Papers/NH3SynthesisDeepTheory/README.zh-CN.md
- Papers/NH3SynthesisDeepTheory/Statement.lean
- Papers/NH3SynthesisDeepTheory/SubsurfaceAndDynamicEnsemble.lean
- Papers/NH3SynthesisMechanisms/VolcanoDecoupling.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 672c6ae915b760fd28c4d01bfcbe316356f39d4a
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-A7-v1
auditors:
  gemini: verified_with_caveats
  gpt: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 36
audited_declarations:
- Papers.NH3SynthesisDeepTheory.lt_mandatory_eight_electron_stoichiometry
- Papers.NH3SynthesisDeepTheory.lt_atp_coupling_floor
- Papers.NH3SynthesisDeepTheory.re_oa_thermodynamic_rescue
- Papers.NH3SynthesisDeepTheory.re_oa_h2_inhibition_monotone
- Papers.NH3SynthesisDeepTheory.re_oa_d2_hd_stoichiometry_bound
- Papers.NH3SynthesisDeepTheory.atp_conformational_ratchet_window
- Papers.NH3SynthesisDeepTheory.dynamic_sei_parabolic_flux_and_fe
- Papers.NH3SynthesisDeepTheory.finite_li_inventory_cumulative_fe_bound
- Papers.NH3SynthesisDeepTheory.non_che_stark_ph_weighted_shift
- Papers.NH3SynthesisDeepTheory.non_che_overpotential_common_mode_invariance
- Papers.NH3SynthesisDeepTheory.non_che_bounded_field_breakthrough_iff
- Papers.NH3SynthesisDeepTheory.hydride_imide_amide_stoichiometric_closure
- Papers.NH3SynthesisDeepTheory.chemical_looping_decoupling_window
- Papers.NH3SynthesisDeepTheory.alkali_promoter_work_function_barrier_shift
- Papers.NH3SynthesisDeepTheory.subsurface_steady_state_equilibrium_ratio
- Papers.NH3SynthesisDeepTheory.subsurface_steady_state_scale_invariance
- Papers.NH3SynthesisDeepTheory.subsurface_transient_initial_slope_and_dilution
- Papers.NH3SynthesisDeepTheory.dynamic_ensemble_apparent_ea_mean
- Papers.NH3SynthesisDeepTheory.dynamic_ensemble_non_arrhenius_convexity
- Papers.NH3SynthesisDeepTheory.dynamic_ensemble_temp_dependent_weight_shift
- Papers.NH3SynthesisDeepTheory.multimode_zpe_product_factorization
- Papers.NH3SynthesisDeepTheory.multimode_single_temp_unidentifiable
- Papers.NH3SynthesisDeepTheory.wigner_tunneling_strict_gt_one_and_limit
- Papers.NH3SynthesisDeepTheory.wigner_log_second_deriv_exact_and_domain
- Papers.NH3SynthesisDeepTheory.two_temperature_kie_linear_inversion
- Papers.NH3SynthesisDeepTheory.three_temperature_wigner_secant_separation
- Papers.NH3SynthesisDeepTheory.ratInterval_add_sound
- Papers.NH3SynthesisDeepTheory.ratInterval_sub_sound
- Papers.NH3SynthesisDeepTheory.ratInterval_mul_sound
- Papers.NH3SynthesisDeepTheory.ratInterval_inv_sound
- Papers.NH3SynthesisDeepTheory.ratInterval_pow_sound
- Papers.NH3SynthesisDeepTheory.rat_exp_taylor_enclosure_sound
- Papers.NH3SynthesisDeepTheory.krawczyk_1d_root_exists_unique
- Papers.NH3SynthesisDeepTheory.krawczyk_2d_normalized_contraction_sound
- Papers.NH3SynthesisDeepTheory.certTree_binary_split_cover_sound
- Papers.NH3SynthesisDeepTheory.joint_multi_observable_certTree_falsification
```

- **Remediation & Formal Invariance (`e681924a` → `672c6ae9`)**: Commit `672c6ae915b760fd28c4d01bfcbe316356f39d4a` resolved all three `SA-M4-A7-v1` findings without altering any theorem signature or proof body: (1) `DynamicInterfaceAndNonCHE.lean:73–76`, `README.md:88`, and `README.zh-CN.md:59` now state explicitly that `h ∈ [0, 1)` is a lower bound on the unrecovered hydrolysis fraction (`h ≤ 1 - Qrec / QN`, encoded via `Qrec ≤ (1 - h) * QN`); (2) the docstrings above `chemical_looping_decoupling_window` in `DynamicInterfaceAndNonCHE.lean:360–362` and `Statement.lean:125–127` (matching `README.md:93` and `README.zh-CN.md:64`) now describe the proved `max_lt_iff` logical equivalence and note that no inter-stage cycle work or thermodynamic coupling is modeled; and (3) stale `ChemPaperLib.Foundations.Stoichiometry` references in `README.md:40` and `README.zh-CN.md:23` were updated to `Chemlib.Foundations.Stoichiometry` (zero remaining `ChemPaperLib` occurrences across the suite). All `36 / 36` registered declarations were verified to have byte-identical `pp.all` types and proof values between `e681924a` and `672c6ae9`, with the `Statement.lean` SHA-256 lock in `scripts/statement_hashes.json` updated from `10d8609dfb862de60d91cd0f6eb386e15c3c236331d1492e191633bedcecbcdc` to `3cabe36af46d34e570a1cbd57222f74f122984d2981e49b7b82bfc6c2d063610` (all other 18 locked hashes untouched).
- **Reviewer A (`Gemini`, `verified_with_caveats`) & Reviewer B (`GPT`, `verified_with_caveats`)**: Both independent read-only reviewers confirmed all three `v1` remediations, `36 / 36` declaration parity, zero prohibited constructs (`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`implemented_by`), and zero blocking findings. Remaining non-blocking caveats noted honestly: (1) four disclosed thin algebraic/logical statements (`chemical_looping_decoupling_window`, `re_oa_thermodynamic_rescue`, `atp_conformational_ratchet_window`, `re_oa_d2_hd_stoichiometry_bound`); (2) omitted nonnegativity guards on auxiliary physical variables (`Qrec` in `finite_li_inventory_cumulative_fe_bound`; `rD₂` and `rHD` in `re_oa_d2_hd_stoichiometry_bound`); (3) reduced-model and abstract-premise scope boundaries (closed-form subsurface transient without ODE derivation; abstract Krawczyk/CertTree soundness kernels; companion LaTeX manuscript under `Papers/NH3SynthesisDeepTheory/paper/` outside `watched_files` scope); and (4) two minor README prose precision notes carried from the parent commit (`README.md:158–159` / `README.zh-CN.md:110` describe `βmax` as the right endpoint of the three observation points whereas the theorem permits `β₃ ≤ βmax` on `[0, βmax]`; `README.md:167–170` / `README.zh-CN.md:113` call the reduced-argument bound the sole restriction whereas `rat_exp_taylor_enclosure_sound` also requires `0 < N`; both theorem tables already state the exact hypotheses).
- **Joint Verdict & Scope Boundary**: Conservative joint verdict **`verified_with_caveats`** (passing; supersedes `SA-M4-A7-v1`). `standard_only` axiom certification is enforced by repository CI on `audited_commit` (`672c6ae915b760fd28c4d01bfcbe316356f39d4a`).

---

## Post-v0.5.0 Independent Dual-Blind Re-Audits (`14f1c6b9`)

### SA-M1-A1-v4


```yaml
record_id: SA-M1-A1-v4
audit_kind: catalog_entry
entry_id: M1-A1
module: Papers/ElectrocatalysisHER_OER
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Papers/ElectrocatalysisHER_OER/Defs.lean
- Papers/ElectrocatalysisHER_OER/HER.lean
- Papers/ElectrocatalysisHER_OER/OERConvergence.lean
- Papers/ElectrocatalysisHER_OER/OERKingAltman.lean
- Papers/ElectrocatalysisHER_OER/OERMonotonicity.lean
- Papers/ElectrocatalysisHER_OER/README.md
- Papers/ElectrocatalysisHER_OER/README.zh-CN.md
- Papers/ElectrocatalysisHER_OER/Statement.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 14f1c6b90795e066556b10f9e1c593685c7464dc
scope: full_registered_decls
derived_status: current
supersedes: SA-M1-A1-v3
auditors:
  gemini: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
- Papers.ElectrocatalysisHER_OER.vht_2d_equiv_1d
- Papers.ElectrocatalysisHER_OER.vht_existsUnique_ness_and_exp_convergence
- Papers.ElectrocatalysisHER_OER.vht_ness_nonzero_current_of_overpotential
- Papers.ElectrocatalysisHER_OER.vht_no_wegscheider_zero_current_counterexample
- Papers.ElectrocatalysisHER_OER.vht_polarization_strictMono
- Papers.ElectrocatalysisHER_OER.oer_existsUnique_steady_and_exp_convergence
- Papers.ElectrocatalysisHER_OER.oer_polarization_strictMono_of_alpha_mem_Icc
- Papers.ElectrocatalysisHER_OER.oer_polarization_ndc_of_alpha_not_mem_Icc
```

- **`checks.symbol`**: All 8 registered declarations in `Papers.ElectrocatalysisHER_OER.Statement` resolve uniquely with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` and unchanged `Statement.lean` hash lock. Volmer–Heyrovsky–Tafel (HER) scalar reduction (`vht_2d_equiv_1d`), unique interior NESS with global exponential convergence (`vht_existsUnique_ness_and_exp_convergence`), nonzero current and positive entropy production under thermodynamic consistency (`vht_ness_nonzero_current_of_overpotential`), non-Wegscheider zero-current counterexample (`vht_no_wegscheider_zero_current_counterexample`), strict cathodic polarization monotonicity (`vht_polarization_strictMono`), and four-step OER global convergence and monotonicity/NDC dichotomy (`oer_existsUnique_steady_and_exp_convergence`, `oer_polarization_strictMono_of_alpha_mem_Icc`, `oer_polarization_ndc_of_alpha_not_mem_Icc`) match the formal statements verbatim.
- **`checks.premises`**: `VHTBVParams` (`Papers/ElectrocatalysisHER_OER/Defs.lean:64–83`) explicitly bundles all nine conditions required for `vht_polarization_strictMono` (`Statement.lean:52–54`): six strictly positive base rates (`kV0_pos`, `kmV0_pos`, `kH0_pos`, `kmH0_pos`, `kT_pos`, `kmT_pos`), `f_pos : 0 < f`, and `αV_mem, αH_mem ∈ Icc (0 : ℝ) 1`. `OERBVParams` (`Defs.lean:170–177`) bundles `a_pos`, `b_pos`, and `f_pos` while leaving `α : Fin 4 → ℝ` unconstrained so the OER `[0, 1]` vs outside-`[0, 1]` dichotomy is explicit. Upstream Butler–Volmer primitives (`Chemlib/Electrochemistry/ButlerVolmer.lean`) match `Defs.lean`.
- **`checks.strength`**: **Prior `needs_revision` resolved (`verified_faithful`)**: Commit `14f1c6b9` restored the `VHTBVParams` hypotheses—strictly positive base rates, `f > 0`, and `α_V, α_H ∈ [0, 1]`—across `Papers/ElectrocatalysisHER_OER/README.md:19,29,33`, `Papers/ElectrocatalysisHER_OER/README.zh-CN.md:20,30,34`, `docs/domains/Electrochemistry.md:12,34`, and `formalization.yaml:84`, without altering any Lean code or `Statement.lean`. Both independent read-only reviewers (`Gemini` and `GPT`) confirmed complete parity between the documentation and all 8 theorems.
- **`boundaries`**: Mean-field closed-simplex surface microkinetics under Butler–Volmer potential coupling with cathodic drive `u = -fη`, omitting mass transport, double-layer structure, and lateral adsorbate interactions. For HER, `vht_polarization_strictMono` is a forward sufficiency theorem inside `α_V, α_H ∈ [0, 1]`; the formalized outside-`[0, 1]` negative-differential-conductance witness is proved for the four-step OER mechanism (`oer_polarization_ndc_of_alpha_not_mem_Icc`).
- **`evidence`**: Catalog entry `M1-A1` (`Non-Equilibrium Global Convergence and Monotonicity of HER/OER Electrocatalytic Microkinetics`, domain `Electrochemistry`, kind `paper`). `standard_only` axiom certification is enforced by repository CI on `audited_commit` (`14f1c6b90795e066556b10f9e1c593685c7464dc`); both independent semantic re-audit sessions were strictly read-only source inspections. Reproducible axiom-audit command:

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ElectrocatalysisHER_OER.Statement \
  Papers.ElectrocatalysisHER_OER.vht_2d_equiv_1d Papers.ElectrocatalysisHER_OER.vht_existsUnique_ness_and_exp_convergence Papers.ElectrocatalysisHER_OER.vht_ness_nonzero_current_of_overpotential \
  Papers.ElectrocatalysisHER_OER.vht_no_wegscheider_zero_current_counterexample Papers.ElectrocatalysisHER_OER.vht_polarization_strictMono Papers.ElectrocatalysisHER_OER.oer_existsUnique_steady_and_exp_convergence \
  Papers.ElectrocatalysisHER_OER.oer_polarization_strictMono_of_alpha_mem_Icc Papers.ElectrocatalysisHER_OER.oer_polarization_ndc_of_alpha_not_mem_Icc
```

### SA-Conjecture-Clar-ZZ-Unimodality-v2


```yaml
record_id: SA-Conjecture-Clar-ZZ-Unimodality-v2
audit_kind: catalog_entry
entry_id: Conjecture-Clar-ZZ-Unimodality
module: Conjectures/ZZUnimodality
watched_files:
- Conjectures/ZZUnimodality/BlockGraph.lean
- Conjectures/ZZUnimodality/BlockGraph/BlockDecomposition.lean
- Conjectures/ZZUnimodality/BlockGraph/BlockGraphIdentity.lean
- Conjectures/ZZUnimodality/BlockGraph/CatacondensedGrammar.lean
- Conjectures/ZZUnimodality/BlockGraph/WeightedForestCounterexample.lean
- Conjectures/ZZUnimodality/Catacondensed.lean
- Conjectures/ZZUnimodality/Catacondensed/Activity.lean
- Conjectures/ZZUnimodality/Catacondensed/Applications.lean
- Conjectures/ZZUnimodality/Catacondensed/Box.lean
- Conjectures/ZZUnimodality/Catacondensed/BoxBands.lean
- Conjectures/ZZUnimodality/Catacondensed/Boxes1.lean
- Conjectures/ZZUnimodality/Catacondensed/Boxes2.lean
- Conjectures/ZZUnimodality/Catacondensed/Boxes3.lean
- Conjectures/ZZUnimodality/Catacondensed/CliqueExpansion.lean
- Conjectures/ZZUnimodality/Catacondensed/CliqueTail.lean
- Conjectures/ZZUnimodality/Catacondensed/Coupling.lean
- Conjectures/ZZUnimodality/Catacondensed/Coverage.lean
- Conjectures/ZZUnimodality/Catacondensed/Enclosure.lean
- Conjectures/ZZUnimodality/Catacondensed/EnclosureData.lean
- Conjectures/ZZUnimodality/Catacondensed/Exposed.lean
- Conjectures/ZZUnimodality/Catacondensed/Geometry.lean
- Conjectures/ZZUnimodality/Catacondensed/LowRanks.lean
- Conjectures/ZZUnimodality/Catacondensed/Main.lean
- Conjectures/ZZUnimodality/Catacondensed/Merge.lean
- Conjectures/ZZUnimodality/Catacondensed/Moments.lean
- Conjectures/ZZUnimodality/Catacondensed/Pointwise.lean
- Conjectures/ZZUnimodality/Catacondensed/Prefix.lean
- Conjectures/ZZUnimodality/Catacondensed/Price.lean
- Conjectures/ZZUnimodality/Catacondensed/RankOrder.lean
- Conjectures/ZZUnimodality/Catacondensed/RealLowRanks.lean
- Conjectures/ZZUnimodality/Catacondensed/Statements.lean
- Conjectures/ZZUnimodality/Catacondensed/Transfer.lean
- Conjectures/ZZUnimodality/Catacondensed/Window.lean
- Conjectures/ZZUnimodality/DERIVATION.md
- Conjectures/ZZUnimodality/DarrochAndPinned.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Consequences.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Darroch.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Enumeration.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Geometry.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Pinned.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Pools.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Statements.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Templates.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Tile.lean
- Conjectures/ZZUnimodality/DarrochAndPinned/Translation.lean
- Conjectures/ZZUnimodality/HexagonalSystems.lean
- Conjectures/ZZUnimodality/HexagonalSystems/CatacondensedBijection.lean
- Conjectures/ZZUnimodality/HexagonalSystems/HexSystem.lean
- Conjectures/ZZUnimodality/HexagonalSystems/RightHalfMonotone.lean
- Conjectures/ZZUnimodality/HexagonalSystems/UnboundedLogConcavityFailure.lean
- Conjectures/ZZUnimodality/Main.lean
- Conjectures/ZZUnimodality/PericondensedPoset.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Boolean.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Core.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Covers.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Examples.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Filters.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Gate.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Gluing.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Intervals.lean
- Conjectures/ZZUnimodality/PericondensedPoset/LogConcavity.lean
- Conjectures/ZZUnimodality/PericondensedPoset/OrdinalSum.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Pinned.lean
- Conjectures/ZZUnimodality/PericondensedPoset/PinnedGeometry.lean
- Conjectures/ZZUnimodality/PericondensedPoset/PinnedPoset.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Spine.lean
- Conjectures/ZZUnimodality/PericondensedPoset/Statements.lean
- Conjectures/ZZUnimodality/README.md
- Conjectures/ZZUnimodality/ShiftedUnimodality/CatacondensedUnimodality.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/CenteredReserveReduction.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/CenteredScalar.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/CenteredTails.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/ForestPrefix.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/ForestRepresentation.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/GraphDeletion.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/GraphFibers.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/LVZTable.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/MatchingTail.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/RootedTreeHardCore.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/SellittoGeometry.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/ShiftedWindow.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/ShiftedWindowAndSmallOrders.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/SmallFiberBounds.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/SmallOrderArithmetic.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/Statements.lean
- Conjectures/ZZUnimodality/ShiftedUnimodality/TiltedMoments.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 14f1c6b90795e066556b10f9e1c593685c7464dc
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-Clar-ZZ-Unimodality-v1
auditors:
  gemini: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 86
audited_declarations:
- ZZCatacondensedUnimod.Statements.catacondensed_small_unimodal
- ZZCatacondensedUnimod.Statements.catacondensed_small_no_valley
- ZZCatacondensedUnimod.Statements.catacondensed_right_half_antitone
- ZZCatacondensedUnimod.Statements.acene_zzPoly_unimodal
- ZZCatacondensedUnimod.Statements.general_catacondensed_zzPoly_unimodal
- ZZCatacondensedUnimod.Statements.shifted_mean_ratio
- ZZCatacondensedUnimod.Statements.mean_div_antitone
- ZZCatacondensedUnimod.Statements.marked_prefix_upper
- ZZCatacondensedUnimod.Statements.marked_prefix_strict
- ZZCatacondensedUnimod.Statements.product_logConcave
- ZZCatacondensedUnimod.Statements.clique_mark_inclusion_coupling
- ZZCatacondensedUnimod.Statements.clique_partition_rank_ratio
- ZZCatacondensedUnimod.Statements.clique_partition_mode_tail
- ZZCatacondensedUnimod.Statements.straight_polynomials
- ZZCatacondensedUnimod.Statements.straight_state
- ZZCatacondensedUnimod.Statements.angular_state
- ZZCatacondensedUnimod.Statements.node_costs
- ZZCatacondensedUnimod.Statements.tail_merge
- ZZCatacondensedUnimod.Statements.rank_boxes_cover
- ZZCatacondensedUnimod.Statements.pointwise
- ZZCatacondensedUnimod.Statements.low_rank_real_unimodal_step
- ZZCatacondensedUnimod.Statements.certified_variance
- ZZCatacondensedUnimod.Statements.certified_tail_price
- ZZCatacondensedUnimod.Statements.activity_row_moments
- ZZCatacondensedUnimod.Statements.lvz_table_checks
- ZZDarrochAndPinned.Statements.darrochModeBound_holds
- ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses
- ZZDarrochAndPinned.Statements.pinnedSystem_zzPoly
- ZZDarrochAndPinned.Statements.pinnedSystem_first_principles
- ZZDarrochAndPinned.Statements.pinnedSystem_cubePoly
- ZZDarrochAndPinned.Statements.pinnedSystem_reverse_shift
- ZZDarrochAndPinned.Statements.pinnedSystem_roots
- ZZDarrochAndPinned.Statements.pinnedSystem_variance_ratio
- ZZDarrochAndPinned.Statements.pinnedSystem_ratio_tendsto
- ZZDarrochAndPinned.Statements.pinnedSystem_ratio_500
- ZZPericondensedPoset.Statements.cubePoly_eq_antichainPoly_shift
- ZZPericondensedPoset.Statements.antichainPoly_coeff
- ZZPericondensedPoset.Statements.antichainPoly_coeff_pos_of_le_width
- ZZPericondensedPoset.Statements.cubePoly_coeff
- ZZPericondensedPoset.Statements.cubePoly_right_half_strict_anti
- ZZPericondensedPoset.Statements.cubePoly_eq_booleanIntervals
- ZZPericondensedPoset.Statements.antichainEquivOrderIdeal_spec
- ZZPericondensedPoset.Statements.booleanInterval_classification
- ZZPericondensedPoset.Statements.principalFilter_orderIso
- ZZPericondensedPoset.Statements.closedInterval_product_of_chains
- ZZPericondensedPoset.Statements.upper_cover_degree_le_three
- ZZPericondensedPoset.Statements.no_order_convex_ordinal_sum_iso
- ZZPericondensedPoset.Statements.Spine.antichainPoly_spine
- ZZPericondensedPoset.Statements.antichainPoly_C2305A9
- ZZPericondensedPoset.Statements.cubePoly_C2305A9_coeffs
- ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_C2305A9
- ZZPericondensedPoset.Statements.cubePoly_combTree3073_coeffs
- ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_combTree3073
- ZZPericondensedPoset.Statements.pinned_shift
- ZZPericondensedPoset.Statements.pinned_roots
- ZZPericondensedPoset.Statements.pinned_moments
- ZZPericondensedPoset.Statements.pinned_ratio_eq
- ZZPericondensedPoset.Statements.pinned_ratio_tendsto
- ZZPericondensedPoset.Statements.pinned_ratio_247
- ZZPericondensedPoset.Statements.pinned_logConcave_unimodal
- ZZPericondensedPoset.Statements.pinnedZZ_logConcave_unimodal
- ZZPericondensedPoset.Statements.pinnedSystem_benzenoid
- ZZPericondensedPoset.Statements.pinnedSystem_card
- ZZUnimodalityProof.Statements.small_graph_unimodal
- ZZUnimodalityProof.Statements.centered_reserve_of_box_certificate
- ZZUnimodalityProof.Statements.forest_shift_unimodal
- ZZUnimodalityProof.Statements.catacondensed_unimodal
- ZZUnimodalityProof.Statements.sellitto_C52_unimodal
- ZZUnimodalityProof.Statements.comb_unimodal
- ZZUnimodalityProof.Statements.sellitto_C52_counts
- ZZUnimodality.zz_log_concavity_unbounded_failure
- ZZUnimodality.zz_log_concavity_false
- ZZUnimodality.combTransfer_unbounded
- ZZUnimodality.zzPoly_comb
- ZZUnimodality.combSystem_card
- ZZBlockGraph.catacondensed_zzPoly_eq_blockGraph_indepPoly_shift
- ZZBlockGraph.catacondensed_shape_identity
- ZZBlockGraph.acene_zzPoly
- ZZBlockGraph.anthracene_zzPoly
- ZZUnimodality.zzPoly_eq_indepPoly_shift
- ZZUnimodality.clarCoverPairEquiv_marks
- ZZBlockGraph.no_positive_weighted_forest_for_hex6
- ZZBlockGraph.hex6_zzPoly
- ZZUnimodality.IsCatacondensedTree.counts
- ZZUnimodality.catacondensedTree_iff_dual_isTree
- ZZUnimodality.right_half_antitone
```

- **`checks.symbol`**: All 86 registered declarations across the 10 exported `Conjectures.ZZUnimodality.*` statement modules resolve uniquely with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, importing only `Mathlib` and suite-internal modules. Weak unimodality (`ShiftedUnimodality/ShiftedWindow.lean:8`), the catacondensed block-graph identity, small-order shifted unimodality (`≤ 24` hexagons), the discharged Darroch mode bound (`Catacondensed/Window.lean:11–13`), the mean-ratio prefix ascent theorems (`Catacondensed/Statements.lean:30–50`), branch recurrences (`:84,96,117`), rank-box and LVZ activity-table checks (`:127–168`), poset ideal classification by maximal elements (`PericondensedPoset/Statements.lean:56`), the infinite pericondensed pinned family (`pinned_ratio_eq`, `pinned_ratio_strictMono`, `pinnedSystem_ratio_tendsto`), and non-unimodal spine/weighted-forest counterexamples match the Lean definitions exactly.
- **`checks.premises`**: All theorem premises are explicit and non-vacuous: `marked_prefix_strict` (`Catacondensed/Statements.lean:46–50`) requires `P ≠ 0`, full-interval `∀ t ∈ Icc (1 : ℝ) (4/3), variance t P ≤ mean t P`, and integer boundary `(k + 1 : ℝ) ≤ mean (4/3) P / 4`; `straight_state`, `angular_state`, and `tail_merge` require `t > 0` (and `AngularProfile`/`AngularNode` where applicable); `RankBox.Valid` and `lvz_table_checks` use finite rational `decide +kernel` checks while `RankBox.pointwise`, `low_rank_real_unimodal_step`, and `activity_row_moments` proceed deductively over real intervals under explicit nonnegativity, calibration, and variance-band hypotheses.
- **`checks.strength`**: **Prior `needs_revision` resolved (`verified_faithful`)**: Commit `14f1c6b9` tightened `Conjectures/ZZUnimodality/DERIVATION.md:9,172,184,194–202,214,224` and `Conjectures/ZZUnimodality/README.md:47–49` with zero edits to any Lean file: (1) weak unimodality (tied peak plateau permitted) and non-strict `StrongLogConcave` / `DarrochModeBound` (allowing tied adjacent modes right of the first mode `h`, illustrated by `[1, 1]` giving `(2 + X)^2 = 4 + 4X + X^2`); (2) exact `P ≠ 0`, full-interval `[1, 4/3]` variance bound, and `k + 1 ≤ μ_{4/3}(P)/4` boundary for strict prefix ascent (with counterexample `P = 1 + X` showing `k ≤ μ_{4/3}(P)/4` fails at `k = 0`); (3) clean separation of finite kernel-decided table checks (`SmallFiberBounds`, `RankBox.Valid`, `lvz_table_checks`) from deductive real-interval steps (`ShiftedWindowAndSmallOrders`, `RankBox.pointwise`, `activity_row_moments`) and explicit `t > 0` / node-profile premises on branch recurrences; (4) `OrderIdeal` classification by the antichain of its maximal elements (`maxElems`); and (5) exact pinned ratio limit `1/2` approached strictly from below (`< 18/25` and `< 1`) without overclaiming tightness. Both independent reviewers (`Gemini` and `GPT`) verified full documentation-to-Lean alignment.
- **`boundaries`**: The general ZZ/Clar unimodality conjecture for arbitrary pericondensed benzenoids remains open and is not claimed. The end-to-end general catacondensed assembly (`general_catacondensed_zzPoly_unimodal_two_hypotheses`) is explicitly conditional on two undischarged external hypotheses (`BlockEnclosureCertificateHolds` and `LVZGeneralTheorem56`), and the companion forest route is conditional on `LVZBridgeHypotheses` and `BoxCertificateHolds`; both boundaries are transparently stated in `README.md` and `DERIVATION.md`.
- **`evidence`**: Catalog entry `Conjecture-Clar-ZZ-Unimodality` (`Clar (ZZ) polynomial of benzenoid systems`, domain `OrganicAndInorganic`, kind `conjecture`). `standard_only` axiom certification is enforced by repository CI on `audited_commit` (`14f1c6b90795e066556b10f9e1c593685c7464dc`); both independent semantic re-audit sessions were strictly read-only source inspections. Reproducible axiom-audit commands:

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.Catacondensed.Statements \
  ZZCatacondensedUnimod.Statements.catacondensed_small_unimodal ZZCatacondensedUnimod.Statements.catacondensed_small_no_valley ZZCatacondensedUnimod.Statements.catacondensed_right_half_antitone \
  ZZCatacondensedUnimod.Statements.acene_zzPoly_unimodal ZZCatacondensedUnimod.Statements.general_catacondensed_zzPoly_unimodal ZZCatacondensedUnimod.Statements.shifted_mean_ratio \
  ZZCatacondensedUnimod.Statements.mean_div_antitone ZZCatacondensedUnimod.Statements.marked_prefix_upper ZZCatacondensedUnimod.Statements.marked_prefix_strict \
  ZZCatacondensedUnimod.Statements.product_logConcave ZZCatacondensedUnimod.Statements.clique_mark_inclusion_coupling ZZCatacondensedUnimod.Statements.clique_partition_rank_ratio \
  ZZCatacondensedUnimod.Statements.clique_partition_mode_tail ZZCatacondensedUnimod.Statements.straight_polynomials ZZCatacondensedUnimod.Statements.straight_state \
  ZZCatacondensedUnimod.Statements.angular_state ZZCatacondensedUnimod.Statements.node_costs ZZCatacondensedUnimod.Statements.tail_merge \
  ZZCatacondensedUnimod.Statements.rank_boxes_cover ZZCatacondensedUnimod.Statements.pointwise ZZCatacondensedUnimod.Statements.low_rank_real_unimodal_step \
  ZZCatacondensedUnimod.Statements.certified_variance ZZCatacondensedUnimod.Statements.certified_tail_price ZZCatacondensedUnimod.Statements.activity_row_moments \
  ZZCatacondensedUnimod.Statements.lvz_table_checks
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.DarrochAndPinned.Statements \
  ZZDarrochAndPinned.Statements.darrochModeBound_holds ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses ZZDarrochAndPinned.Statements.pinnedSystem_zzPoly \
  ZZDarrochAndPinned.Statements.pinnedSystem_first_principles ZZDarrochAndPinned.Statements.pinnedSystem_cubePoly ZZDarrochAndPinned.Statements.pinnedSystem_reverse_shift \
  ZZDarrochAndPinned.Statements.pinnedSystem_roots ZZDarrochAndPinned.Statements.pinnedSystem_variance_ratio ZZDarrochAndPinned.Statements.pinnedSystem_ratio_tendsto \
  ZZDarrochAndPinned.Statements.pinnedSystem_ratio_500
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.PericondensedPoset.Statements \
  ZZPericondensedPoset.Statements.cubePoly_eq_antichainPoly_shift ZZPericondensedPoset.Statements.antichainPoly_coeff ZZPericondensedPoset.Statements.antichainPoly_coeff_pos_of_le_width \
  ZZPericondensedPoset.Statements.cubePoly_coeff ZZPericondensedPoset.Statements.cubePoly_right_half_strict_anti ZZPericondensedPoset.Statements.cubePoly_eq_booleanIntervals \
  ZZPericondensedPoset.Statements.antichainEquivOrderIdeal_spec ZZPericondensedPoset.Statements.booleanInterval_classification ZZPericondensedPoset.Statements.principalFilter_orderIso \
  ZZPericondensedPoset.Statements.closedInterval_product_of_chains ZZPericondensedPoset.Statements.upper_cover_degree_le_three ZZPericondensedPoset.Statements.no_order_convex_ordinal_sum_iso \
  ZZPericondensedPoset.Statements.Spine.antichainPoly_spine ZZPericondensedPoset.Statements.antichainPoly_C2305A9 ZZPericondensedPoset.Statements.cubePoly_C2305A9_coeffs \
  ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_C2305A9 ZZPericondensedPoset.Statements.cubePoly_combTree3073_coeffs ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_combTree3073 \
  ZZPericondensedPoset.Statements.pinned_shift ZZPericondensedPoset.Statements.pinned_roots ZZPericondensedPoset.Statements.pinned_moments \
  ZZPericondensedPoset.Statements.pinned_ratio_eq ZZPericondensedPoset.Statements.pinned_ratio_tendsto ZZPericondensedPoset.Statements.pinned_ratio_247 \
  ZZPericondensedPoset.Statements.pinned_logConcave_unimodal ZZPericondensedPoset.Statements.pinnedZZ_logConcave_unimodal ZZPericondensedPoset.Statements.pinnedSystem_benzenoid \
  ZZPericondensedPoset.Statements.pinnedSystem_card
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.ShiftedUnimodality.Statements \
  ZZUnimodalityProof.Statements.small_graph_unimodal ZZUnimodalityProof.Statements.centered_reserve_of_box_certificate ZZUnimodalityProof.Statements.forest_shift_unimodal \
  ZZUnimodalityProof.Statements.catacondensed_unimodal ZZUnimodalityProof.Statements.sellitto_C52_unimodal ZZUnimodalityProof.Statements.comb_unimodal \
  ZZUnimodalityProof.Statements.sellitto_C52_counts
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.HexagonalSystems.UnboundedLogConcavityFailure \
  ZZUnimodality.zz_log_concavity_unbounded_failure ZZUnimodality.zz_log_concavity_false ZZUnimodality.combTransfer_unbounded \
  ZZUnimodality.zzPoly_comb ZZUnimodality.combSystem_card
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.BlockGraph.BlockGraphIdentity \
  ZZBlockGraph.catacondensed_zzPoly_eq_blockGraph_indepPoly_shift ZZBlockGraph.catacondensed_shape_identity ZZBlockGraph.acene_zzPoly \
  ZZBlockGraph.anthracene_zzPoly
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection ZZUnimodality.zzPoly_eq_indepPoly_shift ZZUnimodality.clarCoverPairEquiv_marks
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.BlockGraph.WeightedForestCounterexample ZZBlockGraph.no_positive_weighted_forest_for_hex6 ZZBlockGraph.hex6_zzPoly
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.HexagonalSystems.HexSystem ZZUnimodality.IsCatacondensedTree.counts ZZUnimodality.catacondensedTree_iff_dual_isTree
scripts/verify_axioms.sh --profile standard_only Conjectures.ZZUnimodality.HexagonalSystems.RightHalfMonotone ZZUnimodality.right_half_antitone
```

### SA-M1-GAC-Comparator-v1


```yaml
record_id: SA-M1-GAC-Comparator-v1
audit_kind: catalog_entry
entry_id: M1-GAC-Comparator
module: ComparatorChallenges/ComplexBalancedGAC.lean
watched_files:
- ComparatorChallenges/ComplexBalancedGAC.lean
- Conjectures/ComplexBalancedGAC.lean
- Papers/ComplexBalancedGAC/ComparatorAdapter.lean
- Papers/ComplexBalancedGAC/GeneralGAC.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
auditors:
  gemini: verified_faithful
  gpt: verified_faithful
verdict: verified_faithful
audited_declarations_count: 1
audited_declarations:
- Papers.ComplexBalancedGAC.ComparatorAdapter.comparator_globalAttractor
```

- **`checks.symbol`**: **PASS** (1/1 registered declaration). `Papers.ComplexBalancedGAC.ComparatorAdapter.comparator_globalAttractor` (`Papers/ComplexBalancedGAC/ComparatorAdapter.lean:74-81`) is a public `theorem` with exact FQN match. Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `@[csimp]`, or `import all` in `ComparatorChallenges/ComplexBalancedGAC.lean`, `Papers/ComplexBalancedGAC/ComparatorAdapter.lean`, `Conjectures/ComplexBalancedGAC.lean`, and `Papers/ComplexBalancedGAC/GeneralGAC.lean`.
- **`checks.premises`**: **PASS**. All hypotheses in `GlobalAttractor` (`ComparatorChallenges/ComplexBalancedGAC.lean:35-42`)—strictly positive rate constants `∀ r, 0 < k r`, existence of a positive complex-balanced equilibrium `∃ c, Balanced N k c`, and strictly positive initial state `Positive x₀`—are explicit, standard, and non-vacuous (e.g., reversible `A ⇌ B` with `d = 2, n = 2, k = 1, c = 1`, or trivial `d = 1, n = 1, source = target = 1`). Degenerate `d = 0` or `n = 0` cases are handled without contradiction.
- **`checks.strength`**: **PASS**. `ComparatorChallenges/ComplexBalancedGAC.lean:10-42` defines mass-action complex-balanced networks (`Network`, `Positive`, `flux`, `netChange`, `field`, `Balanced`, `ForwardSolution`, `GlobalAttractor`) using only 3 Mathlib imports, capturing existence and uniqueness of the positive balanced equilibrium in each positive stoichiometric compatibility class, global forward ODE existence on `[0, ∞)` (`HasDerivWithinAt ... (Set.Ici 0)`), forward invariance of the positive orthant, global convergence to `xStar`, and forward trajectory uniqueness on `[0, ∞)`. `ComparatorAdapter.lean:21-72` proves exact semantic equivalences (`balanced_iff`, `field_eq`, `stoichSubspace_eq`, `forwardSolution_iff`) translating `Network d n` into `Chemlib.Kinetics.ReactionNetwork` and discharges `comparator_globalAttractor` via `Papers.ComplexBalancedGAC.GeneralGAC.general_complex_balanced_gac`. *Informational notes (non-blocking)*: The proof delegates to the multi-file `Papers/ComplexBalancedGAC` suite (which includes `vendor/openai-math-persistence`), as expected for a comparator adapter. Separately, the directory-level `ComparatorChallenges/README.md:29` (outside this entry's watch set) still contains a stale pre-`v0.5.0` reference to `ChemPaperLib`.
- **`boundaries`**: Covers finite `Fin d`-species, `Fin n`-reaction deterministic mass-action ODEs with strictly positive constant rates and forward solutions on `[0, ∞)` (allowing parallel and self-loop reactions); does not model non-mass-action kinetics, boundary initial states, or backward-time extension.
- **`evidence`**: Catalog entry `M1-GAC-Comparator` (`Independent complex-balanced global attractor interface`, domain `Kinetics`, kind `comparator`). `standard_only` axiom certification is enforced by repository CI on `audited_commit` (`086c7b7d619e1ad06ccfa0586fdeb0467392b0fa`); both independent semantic audit sessions (`Gemini` and `GPT`) were strictly read-only source inspections. Reproducible axiom-audit command:

```bash
scripts/verify_axioms.sh --profile standard_only Papers.ComplexBalancedGAC.ComparatorAdapter \
  Papers.ComplexBalancedGAC.ComparatorAdapter.comparator_globalAttractor
```
