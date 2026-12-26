module

public import FormalChemResearch.RefinedBMV.Certificates.Direct

public section
namespace FormalChemResearch.RefinedBMV.Radix

theorem normalized_row {a : Fin 3 → ℝ} {r s : ℝ} (ha : 0 ≤ a 0)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h₁ : a 1 = a 0*r^5) (h₂ : a 2 = a 0*(r*s)^5)
    (x y z : ℝ) (i : Fin 6) :
    row (scale (quinticWeight a 1) x y z) i =
      a 0/5 * row (scale (firstWeight r s) x y z) i := by
  have h014 := normalized_first ha hr hs h₁ h₂ 014 ⟨1,2,2,2,2,rfl⟩ (by decide)
  have h023 := normalized_first ha hr hs h₁ h₂ 023 ⟨1,1,2,2,2,rfl⟩ (by decide)
  have h032 := normalized_first ha hr hs h₁ h₂ 032 ⟨1,1,1,2,2,rfl⟩ (by decide)
  have h041 := normalized_first ha hr hs h₁ h₂ 041 ⟨1,1,1,1,2,rfl⟩ (by decide)
  have h104 := normalized_first ha hr hs h₁ h₂ 104 ⟨0,2,2,2,2,rfl⟩ (by decide)
  have h113 := normalized_first ha hr hs h₁ h₂ 113 ⟨0,1,2,2,2,rfl⟩ (by decide)
  have h122 := normalized_first ha hr hs h₁ h₂ 122 ⟨0,1,1,2,2,rfl⟩ (by decide)
  have h131 := normalized_first ha hr hs h₁ h₂ 131 ⟨0,1,1,1,2,rfl⟩ (by decide)
  have h140 := normalized_first ha hr hs h₁ h₂ 140 ⟨0,1,1,1,1,rfl⟩ (by decide)
  have h203 := normalized_first ha hr hs h₁ h₂ 203 ⟨0,0,2,2,2,rfl⟩ (by decide)
  have h212 := normalized_first ha hr hs h₁ h₂ 212 ⟨0,0,1,2,2,rfl⟩ (by decide)
  have h221 := normalized_first ha hr hs h₁ h₂ 221 ⟨0,0,1,1,2,rfl⟩ (by decide)
  have h230 := normalized_first ha hr hs h₁ h₂ 230 ⟨0,0,1,1,1,rfl⟩ (by decide)
  have h302 := normalized_first ha hr hs h₁ h₂ 302 ⟨0,0,0,2,2,rfl⟩ (by decide)
  have h311 := normalized_first ha hr hs h₁ h₂ 311 ⟨0,0,0,1,2,rfl⟩ (by decide)
  have h320 := normalized_first ha hr hs h₁ h₂ 320 ⟨0,0,0,1,1,rfl⟩ (by decide)
  have h401 := normalized_first ha hr hs h₁ h₂ 401 ⟨0,0,0,0,2,rfl⟩ (by decide)
  have h410 := normalized_first ha hr hs h₁ h₂ 410 ⟨0,0,0,0,1,rfl⟩ (by decide)
  fin_cases i <;> simp only [row, scale,
    h014,h023,h032,h041,h104,h113,h122,h131,h140,h203,h212,h221,h230,h302,h311,h320,h401,h410]
    <;> ring

theorem first_lift {q : Fin 7} {i : Fin 6} {g : Gaps}
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ChartBound g (firstWeight (1+x) (1+y)) q i)
    {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (ho : Monotone a) :
    ChartBound g (quinticWeight a 1) q i := by
  let r := (a 1/a 0)^((1:ℝ)/5)
  let s := (a 2/a 1)^((1:ℝ)/5)
  have hr : 1 ≤ r := Real.one_le_rpow ((one_le_div (ha 0)).mpr (ho (by decide))) (by norm_num)
  have hs : 1 ≤ s := Real.one_le_rpow ((one_le_div (ha 1)).mpr (ho (by decide))) (by norm_num)
  have e (i j : Fin 3) : ((a i/a j)^((1:ℝ)/5))^(5:ℕ) = a i/a j := by
    rw [← Real.rpow_mul_natCast (div_nonneg (ha i).le (ha j).le)]
    norm_num
  have e₁ : a 1 = a 0*r^5 := by unfold r; rw [e,mul_div_cancel₀ _ (ha 0).ne']
  have e₂ : a 2 = a 0*(r*s)^5 := by
    rw [mul_pow,← mul_assoc,← e₁]
    unfold s
    rw [e,mul_div_cancel₀ _ (ha 1).ne']
  have hc := h (r-1) (s-1) (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)
  rw [add_sub_cancel,add_sub_cancel] at hc
  intro u v z hu hv hz
  dsimp only
  rw [normalized_row (ha 0).le (by linarith : 0 ≤ r) (by linarith : 0 ≤ s) e₁ e₂]
  exact mul_nonneg (div_nonneg (ha 0).le (by norm_num)) (hc u v z hu hv hz)

end FormalChemResearch.RefinedBMV.Radix
