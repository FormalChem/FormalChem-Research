module

public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.VariationalPrinciple
public import FormalChem.QuantumChemistry.CoordinateScaling.Dilation
public import FormalChem.QuantumChemistry.ThomasFermi.Energy
public import FormalChem.QuantumChemistry.VirialTheorem

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization

open FormalChem.QuantumChemistry CoordinateScaling MeasureTheory
open VirialTheorem (Space scaledEnergy)
open scoped Topology

variable {n : ℕ}

def interaction (Z : ℝ) (x : Configuration n) : ℝ :=
  electronRepulsion x - Z * ∑ i : Fin n, ‖position i x‖⁻¹

theorem interaction_scale {a : ℝ} (ha : 0 < a) (Z : ℝ) (x : Configuration n) :
    a * interaction Z (a • x) = interaction Z x := by
  rw [interaction, mul_sub, electronRepulsion_scale ha, mul_left_comm a Z, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change a * ‖a • position i x‖⁻¹ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

def form (Z : ℝ) (u : Configuration n → ℂ) :=
  stateKinetic u + statePotential (interaction Z) u

theorem form_scale {a : ℝ} (ha : 0 < a) (Z : ℝ) (u : Configuration n → ℂ) :
    form Z (compressState a u) =
      scaledEnergy (-1) (stateKinetic u) (statePotential (interaction Z) u) a := by
  rw [form, stateKinetic_scale ha, statePotential_scale ha _ (interaction_scale ha Z),
    scaledEnergy, neg_neg, Real.rpow_one]

theorem coulomb_minimum (Z : ℝ) (u : Configuration n → ℂ)
    (hm : IsLocalMin (fun a => form Z (compressState a u)) 1) :
    form Z u = -stateKinetic u ∧ form Z u = statePotential (interaction Z) u / 2 := by
  have hd := VirialTheorem.scaledEnergy_hasDerivAt (-1) (stateKinetic u)
    (statePotential (interaction Z) u)
  have he := hm.hasDerivAt_eq_zero (hd.congr_of_eventuallyEq
    ((lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun _ ha => form_scale ha Z u))
  rw [he] at hd
  exact (VirialTheorem.coulomb_identities hd).2

theorem density_scale {a : ℝ} (ha : 0 < a) (Z C : ℝ) {ρ : Space → ℝ} (hr : 0 ≤ ρ) :
    (∫ x, scale a ρ x) = (∫ x, ρ x) ∧
    ThomasFermi.energy Z (scale a ρ) + diracExchange C (scale a ρ) =
    a ^ 2 * ThomasFermi.kinetic ρ +
      a * (ThomasFermi.potential Z ρ + diracExchange C ρ) := by
  refine ⟨scale_mass ha ρ, ?_⟩
  rw [ThomasFermi.energy, ThomasFermi.kinetic_scale ha hr, ThomasFermi.potential,
    hartree_scale ha, nuclear_scale ha, diracExchange_scale ha C ρ hr, ThomasFermi.potential]
  ring

open Chemlib.QuantumChemistry.Operators QuantumHamiltonianSystem

theorem threshold_equality {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q) (x : (op q).domain)
    {e previous : ℝ} (hx : x.val ≠ 0) (he : (op q).op x = (e : ℂ) • x.val)
    (ht : e ≤ previous) (h : groundEnergy q = previous) : e = groundEnergy q :=
  le_antisymm (ht.trans_eq h.symm) (groundEnergy_le_eigen q x hx he)

open Chemlib.QuantumChemistry.VariationalPrinciple in
theorem finite_threshold [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℂ)
    (h : A.IsHermitian) (v : EuclideanSpace ℂ (Fin n)) (hv : v ≠ 0)
    (ht : rayleigh A v ≤ groundEnergy A h) :
    hermOp A v = (groundEnergy A h : ℂ) • v :=
  (rayleigh_eq_groundEnergy_iff A h v hv).mp (ht.antisymm (rayleigh_ge_groundEnergy A h v hv))

end UniversalIonization
