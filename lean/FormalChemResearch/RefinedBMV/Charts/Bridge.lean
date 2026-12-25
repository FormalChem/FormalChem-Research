module

public import FormalChemResearch.RefinedBMV.Charts.Normalize

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Clearing
noncomputable section

theorem scaled_row {a : Fin 3 → ℝ} {r s : ℝ} (ha : 0 < a 0) (hr : 1 < r) (hs : 1 < s)
    (h₁ : a 1 = a 0*r^5) (h₂ : a 2 = a 0*(r^5*s^5))
    (n : ℕ) (x y z : ℝ) (i : Fin 6) :
    row (scale (quinticWeight a n) x y z) i =
      factor n (a 0) (r^5) (s^5) *
      row (scale (cleared (n:ℝ) (r^5) (s^5) (r^n) (s^n)) x y z) i := by
  have h014 := scaled_weight ha hr hs h₁ h₂ n 014 ⟨1,2,2,2,2,rfl⟩ (by decide)
  have h023 := scaled_weight ha hr hs h₁ h₂ n 023 ⟨1,1,2,2,2,rfl⟩ (by decide)
  have h032 := scaled_weight ha hr hs h₁ h₂ n 032 ⟨1,1,1,2,2,rfl⟩ (by decide)
  have h041 := scaled_weight ha hr hs h₁ h₂ n 041 ⟨1,1,1,1,2,rfl⟩ (by decide)
  have h104 := scaled_weight ha hr hs h₁ h₂ n 104 ⟨0,2,2,2,2,rfl⟩ (by decide)
  have h113 := scaled_weight ha hr hs h₁ h₂ n 113 ⟨0,1,2,2,2,rfl⟩ (by decide)
  have h122 := scaled_weight ha hr hs h₁ h₂ n 122 ⟨0,1,1,2,2,rfl⟩ (by decide)
  have h131 := scaled_weight ha hr hs h₁ h₂ n 131 ⟨0,1,1,1,2,rfl⟩ (by decide)
  have h140 := scaled_weight ha hr hs h₁ h₂ n 140 ⟨0,1,1,1,1,rfl⟩ (by decide)
  have h203 := scaled_weight ha hr hs h₁ h₂ n 203 ⟨0,0,2,2,2,rfl⟩ (by decide)
  have h212 := scaled_weight ha hr hs h₁ h₂ n 212 ⟨0,0,1,2,2,rfl⟩ (by decide)
  have h221 := scaled_weight ha hr hs h₁ h₂ n 221 ⟨0,0,1,1,2,rfl⟩ (by decide)
  have h230 := scaled_weight ha hr hs h₁ h₂ n 230 ⟨0,0,1,1,1,rfl⟩ (by decide)
  have h302 := scaled_weight ha hr hs h₁ h₂ n 302 ⟨0,0,0,2,2,rfl⟩ (by decide)
  have h311 := scaled_weight ha hr hs h₁ h₂ n 311 ⟨0,0,0,1,2,rfl⟩ (by decide)
  have h320 := scaled_weight ha hr hs h₁ h₂ n 320 ⟨0,0,0,1,1,rfl⟩ (by decide)
  have h401 := scaled_weight ha hr hs h₁ h₂ n 401 ⟨0,0,0,0,2,rfl⟩ (by decide)
  have h410 := scaled_weight ha hr hs h₁ h₂ n 410 ⟨0,0,0,0,1,rfl⟩ (by decide)
  fin_cases i <;> simp only [row, scale,
    h014,h023,h032,h041,h104,h113,h122,h131,h140,h203,h212,h221,h230,h302,h311,h320,h401,h410]
    <;> ring

def gaps {n : ℕ} (hn : 0 < n) {r s : ℝ} (hr : 1 < r) (hs : 1 < s) : Gaps :=
  ⟨n,r^5,s^5,s^n,by exact_mod_cast hn,one_lt_pow₀ hr (by decide),
    one_lt_pow₀ hs (by decide),pow_pos (by linarith) _⟩

def ClearedBound (n : ℕ) (q : Fin 7) (i : Fin 6) : Prop :=
  ∀ (hn : 0 < n) (r s : ℝ) (hr : 1 < r) (hs : 1 < s),
    ChartBound (gaps hn hr hs) (cleared (n:ℝ) (r^5) (s^5) (r^n) (s^n)) q i

theorem charts {n : ℕ} (hn : 0 < n) (h : ∀ q i, ClearedBound n q i) : StrictCharts n := by
  intro a ha ho
  let r := (a 1/a 0)^((1:ℝ)/5)
  let s := (a 2/a 1)^((1:ℝ)/5)
  have hr : 1 < r := Real.one_lt_rpow ((one_lt_div (ha 0)).mpr (ho (by decide))) (by norm_num)
  have hs : 1 < s := Real.one_lt_rpow ((one_lt_div (ha 1)).mpr (ho (by decide))) (by norm_num)
  have e (i j : Fin 3) : ((a i/a j)^((1:ℝ)/5))^(5:ℕ) = a i/a j := by
    rw [← Real.rpow_mul_natCast (div_nonneg (ha i).le (ha j).le)]
    norm_num
  have e₁ : a 1 = a 0*r^5 := by unfold r; rw [e,mul_div_cancel₀ _ (ha 0).ne']
  have e₂ : a 2 = a 0*(r^5*s^5) := by
    rw [← mul_assoc,← e₁]
    unfold s
    rw [e,mul_div_cancel₀ _ (ha 1).ne']
  refine ⟨gaps hn hr hs,?_⟩
  intro q i x y z hx hy hz
  dsimp only
  rw [scaled_row (ha 0) hr hs e₁ e₂]
  exact mul_nonneg (factor_pos (ha 0) (one_lt_pow₀ hr (by decide))
    (one_lt_pow₀ hs (by decide)) n).le (h q i hn r s hr hs x y z hx hy hz)

end
end FormalChemResearch.RefinedBMV.Clearing
