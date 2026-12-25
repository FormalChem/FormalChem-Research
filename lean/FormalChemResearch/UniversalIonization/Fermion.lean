module

public import FormalChemResearch.UniversalIonization.Coulomb

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization


open FormalChem.QuantumChemistry CoordinateScaling MeasureTheory
open scoped Topology

abbrev Spin (n : ℕ) := Fin n → Fin 2
abbrev Spinor (n : ℕ) := Spin n → Configuration n → ℂ

variable {n : ℕ}

def permute (p : Equiv.Perm (Fin n)) (x : Configuration n) : Configuration n :=
  WithLp.toLp 2 fun j => x (p j.1, j.2)

def Antisymmetric (F : Spinor n) : Prop :=
  ∀ (p : Equiv.Perm (Fin n)) (s : Spin n) (x : Configuration n),
    F (s ∘ p) (permute p x) = ((Equiv.Perm.sign p : ℤ) : ℂ) * F s x

def dilate (a : ℝ) (F : Spinor n) : Spinor n := fun s => compressState a (F s)

def mass (F : Spinor n) := ∑ s, ∫ x, ‖F s x‖ ^ 2

def kinetic (F : Spinor n) := ∑ s, stateKinetic (F s)
def potential (Z : ℝ) (F : Spinor n) := ∑ s, statePotential (interaction Z) (F s)

theorem dilate_antisymmetric {F : Spinor n} (h : Antisymmetric F) (a : ℝ) :
    Antisymmetric (dilate a F) := by
  intro p s x
  have he : a • permute p x = permute p (a • x) := rfl
  simp only [dilate, compressState, Pi.smul_apply, he, h p s,
    Complex.real_smul]
  ring

theorem mass_dilate (F : Spinor n) {a : ℝ} (ha : 0 < a) :
    mass (dilate a F) = mass F := by simp only [mass, dilate, state_mass ha]

theorem spin_energy_dilate (Z : ℝ) (F : Spinor n) {a : ℝ} (ha : 0 < a) :
    kinetic (dilate a F) + potential Z (dilate a F) =
      VirialTheorem.scaledEnergy (-1) (kinetic F) (potential Z F) a := by
  simp only [kinetic, potential, dilate, stateKinetic_scale ha,
    statePotential_scale ha _ (interaction_scale ha Z), VirialTheorem.scaledEnergy,
    neg_neg, Real.rpow_one, Finset.mul_sum]

/-- The admissible class must encode form regularity, including integrability
of the kinetic and Coulomb integrands. -/
theorem spin_virial {A : Set (Spinor n)} {F : Spinor n} (Z : ℝ)
    (hf : F ∈ A) (hs : Antisymmetric F) (hn : mass F = 1)
    (stable : ∀ a, 0 < a → ∀ G ∈ A, dilate a G ∈ A)
    (minimizes : ∀ G ∈ A, Antisymmetric G → mass G = 1 →
      kinetic F + potential Z F ≤ kinetic G + potential Z G) :
    2*kinetic F + potential Z F = 0 := by
  have hm : IsLocalMin (VirialTheorem.scaledEnergy (-1) (kinetic F) (potential Z F)) 1 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with a ha
    rw [← spin_energy_dilate Z F ha]
    simpa [VirialTheorem.scaledEnergy] using minimizes _ (stable a ha _ hf)
      (dilate_antisymmetric hs a) ((mass_dilate F ha).trans hn)
  have hd := VirialTheorem.scaledEnergy_hasDerivAt (-1) (kinetic F) (potential Z F)
  rw [hm.hasDerivAt_eq_zero hd] at hd
  exact (VirialTheorem.coulomb_identities hd).1

theorem normalized_density {ρ : VirialTheorem.Space → ℝ} {u : Configuration n → ℂ}
    (hd : HasDensity u ρ) (hn : (∫ x, ‖u x‖^2) = 1) {a : ℝ} (ha : 0 < a) :
    HasDensity (compressState a u) (scale a ρ) ∧ (∫ x, scale a ρ x) = n := by
  have h := hd (fun _ => 1) continuous_const ⟨1, by simp⟩
  refine ⟨hd.compress ha, ?_⟩
  rw [scale_mass ha]
  simpa [external, integral_const_mul, hn] using h.symm

theorem exchange_balance {ρ : VirialTheorem.Space → ℝ} (hr : 0 ≤ ρ)
    (orb : Fin n → VirialTheorem.Space → ℂ) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    fockExchange (fun i => scaleOrbital a (orb i)) - diracExchange C (scale a ρ) =
      a * (fockExchange orb - diracExchange C ρ) := by
  rw [fockExchange_scale ha, diracExchange_scale ha C ρ hr, mul_sub]

end UniversalIonization
