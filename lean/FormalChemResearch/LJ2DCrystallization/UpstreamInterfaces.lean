module

public import FormalChemResearch.Common.Main
public import FormalChemResearch.LJ2DCrystallization.Potential
public import Chemlib.ComputationalChemistry.Equivariance
public import Chemlib.StatisticalMechanics.LatticeThermodynamicLimit
public import FormalChem.MaterialsAndSolidState.CrystalPacking
public import FormalChem.MaterialsAndSolidState.Crystallography
public import FormalChem.Foundations.CauchyBinet
public import FormalChem.StatisticalMechanics.StructureFactor

@[expose] public section

noncomputable section

open FormalChemResearch.Common Matrix Filter
open scoped FourierTransform Topology

namespace FormalChemResearch.LJ2DCrystallization.Upstream

/-!
# Native upstream interfaces

Concrete instantiations of the upstream `chemlib@v0.28.0` and
`FormalChem@v0.6.2` declarations on the shared Lennard-Jones stack.
-/

/-! ## Shared potential conventions -/

/-- The `lj12_6` convention `4 (r⁻¹² - r⁻⁶)` and the unit-equilibrium
convention `ljPaper` agree after the length rescaling `t³ = 2`. -/
theorem lj12_6_rescaled {t : ℝ} (ht : t ^ 3 = 2) (s : ℝ) :
    lj12_6.energy (t * s) = ljPaper.energy s :=
  lj_rescale ht s

/-- The shared unit-equilibrium potential attains its minimum `-1` at `1`. -/
theorem ljPaper_minimum_value : ljPaper.energy 1 = -1 :=
  ljPaper_minimum

/-- The `lj12_6` convention attains its minimum `-1` at a positive distance. -/
theorem lj12_6_minimum_value :
    ∃ t : ℝ, 0 < t ∧ t ^ 3 = 2 ∧ lj12_6.energy t = -1 :=
  lj12_6_minimum

/-! ## Equivariance and 3D Lennard-Jones force balance -/

/-- The 3D Lennard-Jones energy is translation invariant. -/
theorem lj3D_translationInvariant (N : ℕ) :
    Chemlib.ComputationalChemistry.Equivariance.IsTranslationInvariant
      (N := Fin N) (pairSum ljPaper.energy) :=
  pairSum_translation ljPaper.energy

/-- The 3D Lennard-Jones energy is invariant under `O(3)`. -/
theorem lj3D_O3Invariant (N : ℕ) :
    Chemlib.ComputationalChemistry.Equivariance.IsO3Invariant
      (N := Fin N) (pairSum ljPaper.energy) :=
  pairSum_O3 ljPaper.energy

/-- Orthogonal equivariance of the Lennard-Jones force in three dimensions. -/
theorem lj3D_force_equivariant {N : ℕ}
    {r : Chemlib.ComputationalChemistry.Equivariance.Config (Fin N)}
    (hr : DifferentiableAt ℝ (pairSum ljPaper.energy) r)
    {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) (i : Fin N) :
    Chemlib.ComputationalChemistry.Equivariance.force (pairSum ljPaper.energy)
        (Chemlib.ComputationalChemistry.Equivariance.applyOrth Q r) i =
      Q *ᵥ Chemlib.ComputationalChemistry.Equivariance.force
        (pairSum ljPaper.energy) r i :=
  Chemlib.ComputationalChemistry.Equivariance.force_orthogonal_equivariant
    (lj3D_O3Invariant N) hr hQ i

/-- The total Lennard-Jones force vanishes by translation invariance. -/
theorem lj3D_sum_force_zero {N : ℕ}
    {r : Chemlib.ComputationalChemistry.Equivariance.Config (Fin N)}
    (hr : DifferentiableAt ℝ (pairSum ljPaper.energy) r) :
    ∑ i, Chemlib.ComputationalChemistry.Equivariance.force
      (pairSum ljPaper.energy) r i = 0 :=
  Chemlib.ComputationalChemistry.Equivariance.sum_force_eq_zero
    (lj3D_translationInvariant N) hr

/-! ## Gram geometry and planar independence -/

/-- The Gram determinant of a planar configuration is nonnegative. -/
theorem planar_gram_det_nonneg {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (Matrix.gram ℝ v).det :=
  FormalChem.Foundations.CauchyBinet.gram_det_nonneg v

/-- Two planar vectors are linearly independent exactly when their Gram
determinant is positive. -/
theorem planar_pair_independent_iff (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ v ↔ 0 < (Matrix.gram ℝ v).det :=
  FormalChem.Foundations.CauchyBinet.linearIndependent_iff_gram_det_pos v

/-- Row Gram determinants are nonnegative by Cauchy-Binet. -/
theorem row_gram_det_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ (A * Aᵀ).det :=
  FormalChem.Foundations.CauchyBinet.det_mul_transpose_nonneg A

/-! ## Crystallography: reciprocal pairing and plane spacing -/

/-- The reciprocal lattice is biorthogonal to the direct lattice. -/
theorem reciprocal_pairing (A : FormalChem.MaterialsAndSolidState.Crystallography.Lattice)
    (hA : A.det ≠ 0) (i j : Fin 3) :
    ∑ k, FormalChem.MaterialsAndSolidState.Crystallography.reciprocal A j k * A i k =
      if i = j then 2 * Real.pi else 0 :=
  FormalChem.MaterialsAndSolidState.Crystallography.reciprocal_biorthogonal A hA i j

/-- Nonzero Miller indices give a positive plane spacing. -/
theorem reciprocal_spacing_pos (A : FormalChem.MaterialsAndSolidState.Crystallography.Lattice)
    (hA : A.det ≠ 0) (hkl : Fin 3 → ℤ) (hhkl : hkl ≠ 0) :
    0 < FormalChem.MaterialsAndSolidState.Crystallography.dSpacing A hkl :=
  FormalChem.MaterialsAndSolidState.Crystallography.dSpacing_pos A hA hkl hhkl

/-! ## Cubic close packing -/

/-- The face-centred cubic packing fraction exceeds the simple cubic one. -/
theorem fcc_packing_exceeds_sc (r : ℝ) (hr : 0 < r) :
    FormalChem.MaterialsAndSolidState.CrystalPacking.simpleCubicPacking r <
      FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentredPacking r :=
  FormalChem.MaterialsAndSolidState.CrystalPacking.simpleCubic_lt_faceCentred r hr

/-- Face-centred spheres touch along a face diagonal. -/
theorem fcc_contact_diagonal (r : ℝ) :
    Real.sqrt 2 *
        FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentredParameter r = 4 * r :=
  FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentred_contact r

/-! ## Structure factor -/

/-- The static structure factor is the Fourier transform of the total
correlation in Mathlib's Fourier convention. -/
theorem structure_factor_fourier_formula (ρ : ℝ)
    (g : FormalChem.StatisticalMechanics.StructureFactor.Space → ℝ)
    (k : FormalChem.StatisticalMechanics.StructureFactor.Space) :
    FormalChem.StatisticalMechanics.StructureFactor.structureFactor ρ g k =
      1 + ρ * 𝓕 (fun x =>
          (FormalChem.StatisticalMechanics.StructureFactor.totalCorrelation g x : ℂ))
        ((2 * Real.pi)⁻¹ • k) :=
  FormalChem.StatisticalMechanics.StructureFactor.structureFactor_fourier ρ g k

/-! ## One-dimensional lattice gas thermodynamic limit -/

open Chemlib.StatisticalMechanics.LatticeThermodynamicLimit

/-- The zero-interaction lattice gas potential. -/
def zeroLatticePotential : Potential where
  R := 0
  φ := fun _ => 0
  M := 0
  cutoff := fun _ _ => rfl
  bounded := fun _ => by simp

/-- Pressure is the thermodynamic limit of the log partition function per site. -/
theorem zero_pressure_limit {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Tendsto (fun n : ℕ => Real.log (zeroLatticePotential.Z β μ n) / n)
      atTop (𝓝 (zeroLatticePotential.pressure hβ μ)) :=
  zeroLatticePotential.pressure_limit hβ μ

/-- The infinite-volume pressure is convex in the chemical potential. -/
theorem zero_pressure_convex {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ Set.univ (zeroLatticePotential.pressure hβ) :=
  zeroLatticePotential.pressure_convex hβ

/-- Ruelle stability of the zero-interaction lattice gas. -/
theorem zero_stable (n : ℕ) (s : Config n) :
    -zeroLatticePotential.B * n ≤ zeroLatticePotential.energy s :=
  zeroLatticePotential.stable s

end FormalChemResearch.LJ2DCrystallization.Upstream
