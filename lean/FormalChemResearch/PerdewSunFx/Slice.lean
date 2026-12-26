module

public import FormalChemResearch.PerdewSunFx.Bernstein
public import FormalChemResearch.PerdewSunFx.Bounds

public section

namespace FormalChemResearch.PerdewSunFx

/-- Homogeneous change of variables in the ordered chart. -/
theorem ordered_slice (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (control : ∀ x y, 0 < x → x ≤ y →
      2*x^3*y^3*(1 + G y x - x - y) ≤ x^6*g x + y^6*g y)
    {a σ u : ℝ} (ha : 0 < a) (hs : 0 < σ) (hs' : σ ≤ 1) (hu : 0 < u) :
    2*σ^3*(1/(2*u) + G (a*u) (a*σ*u)/(2*u) - a/2*(1+σ)) ≤
      g (a*u)/(2*u) + σ^7*(g (a*σ*u)/(2*(σ*u))) := by
  have h := control (a*σ*u) (a*u) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le hs') hu.le)
  apply le_of_mul_le_mul_left _ (show 0 < 2*u*(a*u)^6 by positivity)
  convert h using 1 <;> field_simp <;> ring

/-- A global majorant of the correction removes the far tail. -/
theorem tail_control {x y M z gx gy : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hgx : 0 ≤ gx) (hgy : 0 ≤ gy) (hz : 1 + z ≤ M) (hm : M ≤ x + y) :
    2*x^3*y^3*(1 + z - x - y) ≤ x^6*gx + y^6*gy :=
  (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity)

/-- Exact rounding budget for any bounded trigonometric basis. -/
theorem table_error {D : ℕ} (a b t : Fin (D+2) → Fin (2*D+2) → ℝ)
    (he : ∀ i j, |a i j - b i j| ≤ 1 / 2^56)
    (ht : ∀ i j, |t i j| ≤ 1) :
    |(∑ i, ∑ j, a i j * t i j) - ∑ i, ∑ j, b i j * t i j| ≤
    ((D : ℝ)+2)*(2*D+2)/2^56 := by
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (D+2), ∑ _j : Fin (2*D+2), (1 : ℝ) / 2^56 := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ht i j)).trans (he i j)
    _ = _ := by simp; ring

theorem D128.panel_mass :
    panelIntegral 0 D128.panels = (D128.numerator : ℝ) / (54 * 10^45) := by
  simpa using accumulation_sound _ _ _ _ _ D128.profile_mass.2

theorem D512.panel_mass :
    panelIntegral 0 D512.panels = (D512.numerator : ℝ) / (54 * 10^45) := by
  simpa using accumulation_sound _ _ _ _ _ D512.profile_mass.2

end FormalChemResearch.PerdewSunFx
