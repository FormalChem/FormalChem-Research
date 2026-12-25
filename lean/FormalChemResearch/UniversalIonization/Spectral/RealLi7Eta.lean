module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7FreeSectors
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Overlap
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Moments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian HeSpatial
noncomputable section

attribute [local irreducible] P₃ occ occN qZ E pairW

/-- The free energy pays for the three shifts by 1/5 and leaves 19/500
for the component of the dual fields parallel to the hydrogenic ground state. -/
theorem li_eta (u : H1) (φ : Wave) (h : CoreBound 3 u φ) (η : TriH)
    (hr : remOrth 3 u η) :
    (∑ i, pairW i η) + (3/5 + 19/500 : ℝ) * ‖v3 η‖^2 ≤
      qZ 3 η + (E 3 2 + 14991/2000) * ‖v3 η‖^2 := by
  -- Only double occupation lowers the free energy floor below -27/4.
  have hd : ‖v3 (occ 3 2 η)‖^2 ≤ (1 - 9682/10000) * ‖v3 η‖^2 :=
    (eta_overlap_three h hr).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (li_core_moments u φ h).1 _) (sq_nonneg _))
  obtain ⟨hm,hn⟩ := occ_mass_split 3 (by decide) hr.1
  have hs := free_sectors 3 (by decide) η
  rw [occ_mass_proj 3 (by decide),hn,Nat.cast_ofNat] at hs
  linarith only [hs,hm,hd,sq_nonneg ‖v3 (occ 3 0 η)‖,sq_nonneg ‖v3 η‖]

end
end AtomicIonization.Unconditional
