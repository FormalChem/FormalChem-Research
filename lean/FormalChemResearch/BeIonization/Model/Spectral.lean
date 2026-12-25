module

public import FormalChemResearch.BeIonization.Model.Trial
public import FormalChemResearch.BeIonization.Reduction.Screen
public import FormalChemResearch.BeIonization.Reduction.Radial
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.Operators.KatoRellich
public import Mathlib.Data.ENat.Basic

/-!
`AtomicSpectralModel` is the primary carrier for the ionization theorems and has exactly
the paper's five analytic hypotheses. `QuantumHamiltonianSpectralModel` is a compatibility
interface for an upstream family on one fixed Hilbert space. That fixed space cannot directly
represent the physical sequence of distinct N-electron antisymmetric spaces. The Kato–Rellich
result at the end is a standalone API compatibility check, not an ingredient of the main proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace BeIonization

open Chemlib.QuantumChemistry.Operators

structure AtomicSpectralModel where
  E : ℕ → ℝ
  HasEigenLeThreshold : ℕ → Prop
  radialNegIndex : ℕ → ℝ → ENat
  hvz_mono : ∀ N : ℕ, 2 ≤ N → E N ≤ E (N - 1)
  rayleigh_ritz_1s2_2s2 :
    ∀ (α γ : ℝ), 0 < α → 0 < γ →
      E 4 ≤ NeutralBeTrial.slater1s22s2Energy α γ
  quadratic_removal_constant_screen :
    ∀ (N : ℕ) (U₀ g τ₀ τ₁ τ₂ ε : ℝ),
      4 ≤ N →
      E (N - 1) ≤ U₀ →
      τ₀ < τ₁ → τ₁ < τ₂ → 0 < ε →
      (∀ x : Fin N → HomogeneousBe7.Space,
        (∀ i j, i ≠ j → x i ≠ x j) →
        HomogeneousBe7.weightedRepulsionHalf x - 4 * HomogeneousBe7.radiusSum x ≥
          (N : ℝ) * g) →
      radialNegIndex 0 τ₀ = 0 →
      radialNegIndex 0 τ₁ ≤ (1 : ENat) →
      radialNegIndex 0 τ₂ ≤ (2 : ENat) →
      (∀ ell : ℕ, 1 ≤ ell → radialNegIndex ell τ₂ = 0) →
      (2 * τ₀ + 2 * τ₁ + ((N : ℝ) - 4) * τ₂ + (N : ℝ) * g) - (1 / 2 : ℝ) * U₀ ≥ ε →
      E N = E (N - 1) ∧ ¬HasEigenLeThreshold N
  radial_index_mono_ell :
    ∀ (ell : ℕ) (τ : ℝ), 1 ≤ ell → radialNegIndex ell τ ≤ radialNegIndex 1 τ
  riccati_supersolution :
    ∀ cert : RadialRiccati.RiccatiCert,
      RadialRiccati.RiccatiCertValid cert →
      radialNegIndex cert.ell (cert.tau : ℝ) ≤ (cert.cuts.length : ENat)

structure QuantumHamiltonianSpectralModel (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] extends QuantumHamiltonianSystem ℕ H where
  HasEigenLeThreshold : ℕ → Prop
  radialNegIndex : ℕ → ℝ → ENat
  hvz_mono : ∀ N : ℕ, 2 ≤ N → groundEnergy N ≤ groundEnergy (N - 1)
  rayleigh_ritz_1s2_2s2 :
    ∀ (α γ : ℝ), 0 < α → 0 < γ →
      groundEnergy 4 ≤ NeutralBeTrial.slater1s22s2Energy α γ
  quadratic_removal_constant_screen :
    ∀ (N : ℕ) (U₀ g τ₀ τ₁ τ₂ ε : ℝ),
      4 ≤ N →
      groundEnergy (N - 1) ≤ U₀ →
      τ₀ < τ₁ → τ₁ < τ₂ → 0 < ε →
      (∀ x : Fin N → HomogeneousBe7.Space,
        (∀ i j, i ≠ j → x i ≠ x j) →
        HomogeneousBe7.weightedRepulsionHalf x - 4 * HomogeneousBe7.radiusSum x ≥
          (N : ℝ) * g) →
      radialNegIndex 0 τ₀ = 0 →
      radialNegIndex 0 τ₁ ≤ (1 : ENat) →
      radialNegIndex 0 τ₂ ≤ (2 : ENat) →
      (∀ ell : ℕ, 1 ≤ ell → radialNegIndex ell τ₂ = 0) →
      (2 * τ₀ + 2 * τ₁ + ((N : ℝ) - 4) * τ₂ + (N : ℝ) * g) - (1 / 2 : ℝ) * U₀ ≥ ε →
      groundEnergy N = groundEnergy (N - 1) ∧ ¬HasEigenLeThreshold N
  radial_index_mono_ell :
    ∀ (ell : ℕ) (τ : ℝ), 1 ≤ ell → radialNegIndex ell τ ≤ radialNegIndex 1 τ
  riccati_supersolution :
    ∀ cert : RadialRiccati.RiccatiCert,
      RadialRiccati.RiccatiCertValid cert →
      radialNegIndex cert.ell (cert.tau : ℝ) ≤ (cert.cuts.length : ENat)

def QuantumHamiltonianSpectralModel.toAtomicSpectralModel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : QuantumHamiltonianSpectralModel H) : AtomicSpectralModel where
  E := M.groundEnergy
  HasEigenLeThreshold := M.HasEigenLeThreshold
  radialNegIndex := M.radialNegIndex
  hvz_mono := M.hvz_mono
  rayleigh_ritz_1s2_2s2 := M.rayleigh_ritz_1s2_2s2
  quadratic_removal_constant_screen := M.quadratic_removal_constant_screen
  radial_index_mono_ell := M.radial_index_mono_ell
  riccati_supersolution := M.riccati_supersolution

theorem kato_rellich_shift_surjective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : DenselyDefinedSymmetricOp H} {a b μ : ℝ}
    (h : A.IsRelativelyBounded B a b) (hμ : b / (1 - a) < μ)
    (hp : Function.Surjective (A.shift (μ * Complex.I)))
    (hm : Function.Surjective (A.shift (-(μ * Complex.I)))) :
    Function.Surjective ((A.perturb B h.dom).shift (μ * Complex.I)) ∧
    Function.Surjective ((A.perturb B h.dom).shift (-(μ * Complex.I))) :=
  DenselyDefinedSymmetricOp.kato_rellich h hμ hp hm

end BeIonization
