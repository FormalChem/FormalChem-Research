module

public import FormalChemResearch.UniversalIonization.Coulomb

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization


theorem large_scale {x : ℝ} (hx : 50 ≤ x^3) : 1 ≤ x ∧ 175 ≤ x^4 := by
  have hl : 7/2 ≤ x := by
    by_contra! h
    have hh : x ^ 3 < (7/2 : ℝ)^3 := (Odd.strictMono_pow (by decide : Odd 3)) h
    linarith
  constructor
  · linarith
  · linarith only [mul_le_mul hx hl (by norm_num) (by linarith : 0 ≤ x^3)]

theorem exterior_errors {x N a : ℝ} (hx : 50 ≤ x^3)
    (hN : N ≤ 2*x^42) (ha : 0 < a) (hal : 1 ≤ 4*x^14*a) :
    1 + 6*N*(1/(4*x^35))/a + Real.sqrt (7*N/a) ≤ x^36/2 := by
  obtain ⟨h1, h4⟩ := large_scale hx
  have hp : 0 < x := by linarith
  have hdiv : 1/a ≤ 4*x^14 := (div_le_iff₀ ha).mpr hal
  have hsm : 6*N*(1/(4*x^35))/a ≤ 12*x^21 := calc
    _ = 6*N*(1/(4*x^35))*(1/a) := by ring
    _ ≤ 6*(2*x^42)*(1/(4*x^35))*(4*x^14) := by gcongr
    _ = _ := by field_simp; ring
  have hs : Real.sqrt (7*N/a) ≤ 8*x^28 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ = 7*N*(1/a) := by ring
      _ ≤ 7*(2*x^42)*(4*x^14) := by gcongr
      _ ≤ _ := by linarith only [pow_pos hp 56]
  have h8 : 42 ≤ x^8 := by linarith [pow_le_pow_right₀ h1 (by decide : 4 ≤ 8)]
  linarith only [hsm, hs, one_le_pow₀ h1 (n := 28),
    pow_le_pow_right₀ h1 (by decide : 21 ≤ 28),
    mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ x^28)]

theorem field_error {x a : ℝ} (hp : 0 < x) (ha : a ≤ 5*(2/x^5)) :
    14 * Real.sqrt (a*(8*x^77)) ≤ 251/2*x^36 := by
  have h : a * x^5 ≤ 10 := by
    rw [← mul_div_assoc] at ha
    linarith only [(le_div_iff₀ (by positivity : 0 < x^5)).mp ha]
  have hu : Real.sqrt (a*(8*x^77)) ≤ 251/28*x^36 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^72), pow_pos hp 72]
  linarith only [hu]

theorem near_cost {x a N Δ v : ℝ} (hx : 50 ≤ x^3) (hn : 0 ≤ N) (hN : N ≤ 2*x^42)
    (ha : 0 < a) (hal : 1 ≤ 4*x^14*a) (hau : a ≤ 5*(2/x^5))
    (h : ∀ w : ℝ, 0 < w → w ≤ a/2 →
      v^2/(10*a) ≤ 8*x^77 + Real.pi^2*N/(8*w^2) + 2*x^42*Δ*w/a^2) :
    v^2 ≤ 800*(x^36)^2 + 84*(x^36)^2 + 5/3*x^36*Δ := by
  obtain ⟨h1, h4⟩ := large_scale hx
  have hp : 0 < x := by linarith
  have hw : a/(12*x^6) ≤ a/2 := by
    apply div_le_div_of_nonneg_left ha.le (by norm_num)
    linarith only [one_le_pow₀ h1 (n := 6)]
  have hh := (div_le_iff₀ (by positivity : 0 < 10*a)).mp (h _ (by positivity) hw)
  have hdiv : 1/a ≤ 4*x^14 := (div_le_iff₀ ha).mpr hal
  have hπ : Real.pi^2 ≤ 10 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hc : 180*Real.pi^2*N*x^12*(1/a) ≤ 84*(x^36)^2 := calc
    _ ≤ 180*10*(2*x^42)*x^12*(4*x^14) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ x^68), pow_pos hp 68]
  rw [← mul_div_assoc] at hau
  have hk := (le_div_iff₀ (by positivity : 0 < x^5)).mp hau
  refine hh.trans ?_
  calc
    _ = 80*(a*x^5)*x^72 + 180*Real.pi^2*N*x^12*(1/a) + 5/3*x^36*Δ := by field_simp; ring
    _ ≤ _ := by linarith only [hc, mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ x^72)]

end UniversalIonization
