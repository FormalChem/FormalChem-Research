module

public import FormalChem.QuantumChemistry.CoordinateScaling.Dilation
public import FormalChem.QuantumChemistry.VirialTheorem

/-!
# Continuum scaling and virial bridge

The paper's continuum scaling laws for three-dimensional Coulomb functionals are consumed
directly from `FormalChem.QuantumChemistry.CoordinateScaling.Dilation` and
`FormalChem.QuantumChemistry.VirialTheorem`. In particular the kinetic/Weizsäcker/Thomas–Fermi
functionals scale quadratically, the Coulomb/Hartree/nuclear/exchange functionals scale linearly,
density dilation preserves particle number, the interacting Levy–Lieb infimum transforms by the
dilation of the constrained fiber, and the homogeneous virial identity gives `2 T + V = 0` for a
Coulomb bound state.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open FormalChem.QuantumChemistry.CoordinateScaling
open FormalChem.QuantumChemistry.VirialTheorem

namespace FormalChemResearch.CoulombHKVRep.Model.ContinuumScaling

/-- Three-dimensional Euclidean position space `ℝ³` (upstream `VirialTheorem.Space`). -/
abbrev Space := FormalChem.QuantumChemistry.VirialTheorem.Space

/-- Coordinate dilation preserves total particle number. -/
theorem density_scale_mass (a : ℝ) (ha : 0 < a) (rho : Space → ℝ) :
    (∫ x, scale a rho x) = ∫ x, rho x :=
  scale_mass ha rho

/-- The Weizsäcker gradient functional scales quadratically. -/
theorem weizsaecker_scaling (a : ℝ) (ha : 0 < a) (rho : Space → ℝ) :
    weizsaecker (scale a rho) = a ^ 2 * weizsaecker rho :=
  weizsaecker_scale ha rho

/-- The Thomas–Fermi kinetic functional scales quadratically. -/
theorem thomasFermi_scaling (a : ℝ) (ha : 0 < a) (C : ℝ) (rho : Space → ℝ)
    (hr : ∀ x, 0 ≤ rho x) :
    thomasFermi C (scale a rho) = a ^ 2 * thomasFermi C rho :=
  thomasFermi_scale ha C rho hr

/-- The Dirac exchange functional scales linearly. -/
theorem diracExchange_scaling (a : ℝ) (ha : 0 < a) (C : ℝ) (rho : Space → ℝ)
    (hr : ∀ x, 0 ≤ rho x) :
    diracExchange C (scale a rho) = a * diracExchange C rho :=
  diracExchange_scale ha C rho hr

/-- The classical Hartree self-energy scales linearly. -/
theorem hartree_scaling (a : ℝ) (ha : 0 < a) (rho : Space → ℝ) :
    hartree (scale a rho) = a * hartree rho :=
  hartree_scale ha rho

/-- The nuclear attraction energy scales linearly. -/
theorem nuclear_scaling (a : ℝ) (ha : 0 < a) (Z : ℝ) (rho : Space → ℝ) :
    nuclear Z (scale a rho) = a * nuclear Z rho :=
  nuclear_scale ha Z rho

/-- The Fock exchange energy scales linearly under norm-preserving orbital dilation. -/
theorem fockExchange_scaling {n : ℕ} (a : ℝ) (ha : 0 < a) (orb : Fin n → Space → ℂ) :
    fockExchange (fun i => scaleOrbital a (orb i)) = a * fockExchange orb :=
  fockExchange_scale ha orb

/-- Pullback of the external potential under a density dilation. -/
theorem external_pullback_bridge (a : ℝ) (ha : 0 < a) (v rho : Space → ℝ) :
    external v (scale a rho) = ∫ x, v (a⁻¹ • x) * rho x :=
  external_pullback ha v rho

/-- The interacting Levy–Lieb functional transforms by the dilated constrained fiber. -/
theorem levyLieb_scaling {n : ℕ} {A : Set (FormalChem.QuantumChemistry.CoordinateScaling.Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A)
    {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    levyLieb A (scale a rho) =
      sInf ((fun u => a ^ 2 * stateKinetic u + a * statePotential electronRepulsion u) ''
        fiber A rho) :=
  levyLieb_scale hA ha rho

/-- The scaled-energy function for a Coulomb potential `k = -1`. -/
theorem coulomb_scaledEnergy (T V a : ℝ) :
    scaledEnergy (-1) T V a = a ^ 2 * T + a * V := by
  simp [scaledEnergy]

/-- Coulomb virial identities: `2 T + V = 0`, `T + V = -T`, `T + V = V / 2`. -/
theorem coulomb_virial_identities {T V : ℝ} (h : HasDerivAt (scaledEnergy (-1) T V) 0 1) :
    2 * T + V = 0 ∧ T + V = -T ∧ T + V = V / 2 :=
  coulomb_identities h

/-- Coulomb bound-state signs and the ratio `-V / T = 2`. -/
theorem coulomb_bound_state_bridge {T V : ℝ} (hT : 0 < T)
    (h : HasDerivAt (scaledEnergy (-1) T V) 0 1) :
    T + V < 0 ∧ V = 2 * (T + V) ∧ V < 0 ∧ -V / T = 2 :=
  coulomb_bound_state hT h

/-- Exact minimum of the Coulomb scaling energy with its unique positive optimizer. -/
theorem coulomb_scaling_minimum_bridge {T V : ℝ} (hT : 0 < T) (hV : V < 0) :
    let a := optimalScale T V
    0 < a ∧ IsMinOn (scaledEnergy (-1) T V) (Ioi 0) a ∧
      (∀ b ∈ Ioi (0 : ℝ), IsMinOn (scaledEnergy (-1) T V) (Ioi 0) b → b = a) ∧
      2 * (a ^ 2 * T) + a * V = 0 ∧
      scaledEnergy (-1) T V a = -(V ^ 2) / (4 * T) ∧
      scaledEnergy (-1) T V a ≤ scaledEnergy (-1) T V 1 ∧
      (2 * T + V ≠ 0 → scaledEnergy (-1) T V a < scaledEnergy (-1) T V 1) :=
  coulomb_scaling_minimum hT hV

/-- Orbital compression preserves mass and scales the kinetic and potential integrals. -/
theorem compress_energy_bridge {a k : ℝ} (ha : 0 < a) (ψ W : Space → ℝ)
    (hW : ∀ b : ℝ, 0 < b → ∀ x, W (b • x) = b ^ k * W x) :
    kinetic (compress a ψ) + (∫ x, W x * compress a ψ x ^ 2) =
      scaledEnergy k (kinetic ψ) (∫ x, W x * ψ x ^ 2) a :=
  compress_energy ha ψ W hW

/-- A variational local minimum under compression obeys the homogeneous virial identity. -/
theorem compression_minimum_virial_bridge (ψ W : Space → ℝ) {k : ℝ}
    (hW : ∀ b : ℝ, 0 < b → ∀ x, W (b • x) = b ^ k * W x)
    (hm : IsLocalMin (fun a => kinetic (compress a ψ) + ∫ x, W x * compress a ψ x ^ 2) 1) :
    2 * kinetic ψ = k * ∫ x, W x * ψ x ^ 2 :=
  compression_minimum_virial ψ W hW hm

/-- The optimal Coulomb trial state and its strict energy gap. -/
theorem coulomb_trial_optimum_bridge (ψ : Space → ℝ) (Z : ℝ)
    (hψ : ∫ x, ψ x ^ 2 = 1) (hT : 0 < kinetic ψ) (hV : potential Z ψ < 0) :
    let a := optimalScale (kinetic ψ) (potential Z ψ)
    let E := fun b => kinetic (compress b ψ) + potential Z (compress b ψ)
    0 < a ∧ (∫ x, compress a ψ x ^ 2) = 1 ∧
      2 * kinetic (compress a ψ) + potential Z (compress a ψ) = 0 ∧
      E a = -(potential Z ψ ^ 2) / (4 * kinetic ψ) ∧
      ∀ b > 0, b ≠ a → E a < E b :=
  coulomb_trial_optimum ψ Z hψ hT hV

/-- The hydrogenic orbital family attains its minimum exactly at `ζ = Z`. -/
theorem hydrogenic_minimum_bridge {Z : ℝ} (hZ : 0 < Z) :
    let E := fun ζ => kinetic (orbital ζ) + potential Z (orbital ζ)
    E Z = -(Z ^ 2) / 2 ∧ E Z = -kinetic (orbital Z) ∧
      E Z = potential Z (orbital Z) / 2 ∧
      IsMinOn E (Ioi 0) Z ∧ (∀ ζ ∈ Ioi (0 : ℝ), E ζ = E Z ↔ ζ = Z) :=
  hydrogenic_minimum hZ

end FormalChemResearch.CoulombHKVRep.Model.ContinuumScaling
