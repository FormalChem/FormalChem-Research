module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Angular
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Decompose
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Spin

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian HeSpatial
open scoped InnerProductSpace
set_option maxHeartbeats 1200000

attribute [local irreducible] qZ E formEnergy fermionGraphValue dual

theorem real_li_three_form_lower (F : fermionGraph 3) :
    -(14991 / 2000 : ℝ) * ‖fermionGraphValue 3 F‖ ^ 2 ≤ formEnergy 3 (graphFormVector F) := by
  obtain ⟨u,φ,h,_⟩ := li_core_temple.2.2
  have hm : 0 < pairMass 3 φ := lt_of_lt_of_le (by norm_num) (li_core_moments u φ h).1
  have component (ψ : TriH) (hψ : alt ψ) :
      (-(14991 / 2000) - E 3 2) * ‖v3 ψ‖^2 ≤ qZ 3 ψ := by
    obtain ⟨f,η,hf,hr,rfl⟩ := core_valence_three h hm ψ hψ
    by_contra! hlt
    obtain ⟨a,b,hab⟩ := li_duals u φ h f hf _ (half_pos (sub_pos.mpr hlt))
    linarith only [hlt,hab,li_dual_reduction u φ h η f hr hf a b]
  have hb := spin_shift_lower 3 _ component F
  rw [Nat.cast_ofNat,← add_sub_assoc,add_comm (E 3 2),add_sub_cancel_right] at hb
  exact hb

end AtomicIonization.Unconditional
