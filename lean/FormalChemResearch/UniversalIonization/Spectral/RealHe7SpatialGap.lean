module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Excited
public import FormalChemResearch.UniversalIonization.Spectral.RealHeGroundMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

theorem HeSpatial.Ground.sharp_floor {u : H1} (h : Ground u) (v : H1)
    (ho : ⟪val u,val v⟫_ℂ = 0) :
    -(35/16 : ℝ) * ‖val v‖ ^ 2 ≤ energyOf v := by
  rw [← lift_mass, ← lift_energy]
  exact real_he_excited_lower _ ((lift_mass u).trans h.1) h.2 _ ((lift_inner _ _).trans ho)

theorem IsHeGroundSpatialSinglet.sharp_floor {φ : Wave} (h : IsHeGroundSpatialSinglet φ)
    (v : H1) (ho : (∫ x, star (amp φ x) * val v x) = 0) :
    -(35/16 : ℝ) * ‖val v‖ ^ 2 ≤ energyOf v := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  exact hg.sharp_floor v ((rep_inner hr v).trans ho)

theorem he_sharp_gap_lower : (5/7 : ℝ) ≤ -(35/16 : ℝ) - E 2 2 := by
  linarith only [real_he_22_upper]

theorem real_he_spatial_gap :
    ∀ φ : HeSpatial.Wave, IsHeGroundSpatialSinglet φ →
      HeSpatial.Gap φ (-(35 / 16 : ℝ) - E 2 2) ∧ (5 / 7 : ℝ) ≤ -(35 / 16 : ℝ) - E 2 2 := by
  intro φ h
  refine ⟨?_, he_sharp_gap_lower⟩
  intro v ho
  rw [add_sub_cancel]
  exact h.sharp_floor v ho

theorem IsHeGroundSpatialSinglet.gap_five_sevenths {φ : Wave}
    (h : IsHeGroundSpatialSinglet φ) : Gap φ (5/7) := by
  intro v ho
  exact (mul_le_mul_of_nonneg_right (by linarith only [he_sharp_gap_lower] :
    E 2 2 + 5/7 ≤ -(35/16 : ℝ)) (sq_nonneg _)).trans (h.sharp_floor v ho)

end
end AtomicIonization.Unconditional
