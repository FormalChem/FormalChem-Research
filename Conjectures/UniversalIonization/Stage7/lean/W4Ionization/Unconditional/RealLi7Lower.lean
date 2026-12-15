import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Form
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Atom

namespace W4Ionization.Unconditional
open OAI.CoulombAtom RealHamiltonian
set_option maxHeartbeats 800000

attribute [local irreducible] E energy fermionGraph fermionGraphValue graphFormVector formEnergy

theorem real_li_three_lower :
    -(14991 / 2000 : ℝ) ≤ E 3 3 := by
  rw [E_eq_variational,Nat.cast_ofNat]
  by_contra! hlt
  obtain ⟨F,hn,he⟩ := quantum_sector_near_minimizer (3 : ℝ) 3 (sub_pos.mpr hlt)
  rw [add_comm,sub_add_cancel] at he
  have hf := real_li_three_form_lower F
  rw [hn,mul_one] at hf
  exact he.not_ge hf

end W4Ionization.Unconditional
