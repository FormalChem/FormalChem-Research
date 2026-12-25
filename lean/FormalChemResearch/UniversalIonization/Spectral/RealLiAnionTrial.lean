module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiAnionIntegrals
public import FormalChemResearch.UniversalIonization.Screening.VariationalBridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open OAI.CoulombAtom RealHamiltonian
open RealLiAnionCert (D mass numerator liCert)
open RealLiAnionIntegrals

theorem li_anion_cert_mass_pos : 0 < (mass : ℝ) := by
  exact_mod_cast liCert.2.2.2.2.2.2.1

theorem li_anion_cert_upper : (numerator : ℝ) / mass ≤ -(374851 / 50000 : ℝ) := by
  have h : 50000 * (numerator : ℝ) ≤ -374851 * (mass : ℝ) := by
    exact_mod_cast liCert.2.2.2.2.2.2.2.1
  rw [div_le_iff₀ li_anion_cert_mass_pos]
  linear_combination h / 50000

theorem real_li_anion_upper :
    AtomicIonization.RealHamiltonian.E 3 4 ≤ -(374851 / 50000 : ℝ) := by
  obtain ⟨ψ,hψ,hm,he⟩ := li_anion_trial_mass_energy_eq
  have hd : 0 < (D : ℝ) := by exact_mod_cast (by decide : 0 < D)
  have hpos := li_anion_cert_mass_pos
  have hp : 0 < formMass ψ := by rw [hm]; positivity
  have hv : E 3 4 ≤ formEnergy 3 ψ / formMass ψ := by
    rw [E_eq_variational, le_div_iff₀ hp]
    exact hψ.energy_mul_mass_le (by positivity)
  refine hv.trans (le_trans (le_of_eq ?_) li_anion_cert_upper)
  rw [hm, he]
  field_simp

end AtomicIonization.Unconditional
