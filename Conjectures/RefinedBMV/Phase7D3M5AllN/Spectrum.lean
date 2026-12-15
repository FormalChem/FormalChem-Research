import MatrixReduction
import Charts
import Homogeneous

namespace RefinedBMV.Phase7H
noncomputable section

def spectrum (b c : ℝ) : V := ![1,b,b*c]

private theorem delta_scale (n : ℕ) {x : Fin 5 → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) :
    deltaKernel n 5 (fun i => s * x i) = s ^ n * deltaKernel n 5 x := by
  have hmono (c : Fin 5 → ℕ) (hc : c ∈ compositions n 5) :
      (∏ j, (s * x j) ^ c j) = s ^ n * ∏ j, x j ^ c j := by
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_compositions.mp hc]
  unfold deltaKernel kappaKernel
  rw [Finset.sum_congr rfl hmono, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.mul_rpow (pow_nonneg hs _) (Finset.prod_nonneg (fun j _ => hx j)),
    ← Real.rpow_natCast_mul hs]
  norm_num
  ring_nf
  rw [Real.rpow_natCast]

theorem slots_scale (n : ℕ) {a : V} (ha : ∀ i, 0 ≤ a i) {s : ℝ} (hs : 0 ≤ s) :
    slots n (fun i => s*a i) = (slots n a).mul (s^n) := by
  have h (i j k l r : I) : kernels n (fun t => s * a t) i j k l r =
      s^n * kernels n a i j k l r := by
    unfold kernels
    rw [← delta_scale n (x := ![a i,a j,a k,a l,a r]) (by intro p; fin_cases p <;> exact ha _) hs]
    congr 1
    funext p
    fin_cases p <;> rfl
  simp only [slots, weights, h, Weights.mul]

theorem rows_mul {w : Weights} {d : ℝ} (hd : 0 < d) (hr : Rows w) : Rows (w.mul d) := by
  have h : (w.mul d).mul d⁻¹ = w := by
    cases w
    simp only [Weights.mul, inv_mul_cancel_left₀ hd.ne']
  exact rows_of_mul (inv_pos.mpr hd) (by rwa [h])

theorem strictRows_of_exp {n : ℕ}
    (h : ∀ t u : ℝ, 0 < t → 0 < u →
      Rows (slots n (spectrum (Real.exp (5*t)) (Real.exp (5*u))))) : StrictRows n := by
  intro a ha h1 h2
  have ha' := ha.trans h1
  have ht := lt_div_iff₀ ha |>.mpr (by simpa using h1 : 1*a 0 < a 1)
  have hu := lt_div_iff₀ ha' |>.mpr (by simpa using h2 : 1*a 1 < a 2)
  have e := h (Real.log (a 1 / a 0) / 5) (Real.log (a 2 / a 1) / 5)
    (by have := Real.log_pos ht; positivity) (by have := Real.log_pos hu; positivity)
  rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0), mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0),
    Real.exp_log (by linarith), Real.exp_log (by linarith)] at e
  let v := spectrum (a 1 / a 0) (a 2 / a 1)
  have hv : ∀ i, 0 ≤ v i := by
    have := ha'.trans h2
    intro i
    fin_cases i <;> simp [v, spectrum] <;> positivity
  have he : (fun i => a 0*v i) = a := by
    funext i
    fin_cases i <;> simp [v, spectrum] <;> field_simp
  have h' := rows_mul (pow_pos ha n) e
  rwa [← slots_scale n hv ha.le, he] at h'

theorem choose4 (n : ℕ) :
    24 * ((compositions n 5).card : ℝ) = ((n:ℝ)+1) * (n+2) * (n+3) * (n+4) := by
  rw [card_compositions n 5 (by decide)]
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose (n+4) 4)
  simp [Nat.descFactorial, Nat.factorial] at h
  change 24 * (Nat.choose (n+4) 4 : ℝ) = _
  linarith

theorem scaled_kernel (n : ℕ) (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    24 * ((compositions n 5).card : ℝ) * deltaKernel n 5 ![a^5,b^5,c^5,d^5,e^5] =
    24 * homog n ![a^5,b^5,c^5,d^5,e^5] -
      (((n:ℝ)+1)*(n+2)*(n+3)*(n+4)) * (a*b*c*d*e)^n := by
  have prod : ∏ i, (![a^5,b^5,c^5,d^5,e^5] : Fin 5 → ℝ) i = (a*b*c*d*e)^5 := by
    simp [Fin.prod_univ_five,mul_pow]
  have hv : 0 ≤ a*b*c*d*e := by positivity
  rw [deltaKernel, prod, ← Real.rpow_natCast_mul hv,
    show ((5:ℕ):ℝ) * ((n:ℝ)/(5:ℕ)) = n by norm_num; ring, Real.rpow_natCast,
    ← choose4, mul_sub]
  congr 1
  unfold kappaKernel homog
  have hC : ((compositions n 5).card : ℝ) ≠ 0 := by
    rw [card_compositions n 5 (by decide)]; exact_mod_cast Nat.choose_ne_zero (by omega)
  field_simp

end
end RefinedBMV.Phase7H
