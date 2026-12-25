module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Separator
public import FormalChemResearch.UniversalIonization.Spectral.RealHeTempleMain

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

attribute [local irreducible] E H fermionGraph fermionGraphValue graphFormVector
  coulombFormOperator formEnergy

private theorem cancel_overlap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y w : V) (hw : ⟪w,x⟫_ℂ ≠ 0) :
    ⟪w,(-⟪w,y⟫_ℂ / ⟪w,x⟫_ℂ) • x + y⟫_ℂ = 0 := by
  rw [inner_add_right,inner_smul_right,div_mul_cancel₀ _ hw,neg_add_cancel]

set_option maxHeartbeats 1400000 in
theorem real_he_excited_lower :
    ∀ Φ : fermionGraph 2, ‖fermionGraphValue 2 Φ‖ ^ 2 = 1 →
      WeakEigen 2 (E 2 2) Φ → HeComplementFloor Φ (-(35 / 16 : ℝ)) := by
  intro Φ hn h G ho
  have hp := he_ground_overlap_ne hn h
  let z := -⟪he1s2Singlet, fermionGraphValue 2 G⟫_ℂ /
    ⟪he1s2Singlet, fermionGraphValue 2 Φ⟫_ℂ
  have hz : ⟪he1s2SingletValue, fermionGraphValue 2 (z • Φ + G)⟫_ℂ = 0 := by
    rw [map_add,map_smul]
    exact cancel_overlap (fermionGraphValue 2 Φ) (fermionGraphValue 2 G) he1s2SingletValue hp
  have hb := real_he_sharp_separator (z • Φ + G)
  obtain ⟨hm, hq⟩ := he_weak_split hn h ho z
  rw [hz, hm, hq, norm_zero] at hb
  have he : E 2 2 ≤ -(35 / 16 : ℝ) := by linarith only [real_he_22_upper]
  linarith only [hb, mul_le_mul_of_nonneg_right he (sq_nonneg ‖z‖)]

end
end AtomicIonization.Unconditional
