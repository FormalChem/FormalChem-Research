import Stage7CClosure.InteriorKernel
import Stage7CClosure.InteriorPrice
import Stage7CClosure.TailClosure

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option exponentiation.threshold 1024

theorem damp_eq : val damp = (spec.alpha : ℝ) := by
  change val damp = (damping : ℝ)
  norm_num [damping, val, damp, D]

theorem one_eq : val D = 1 := div_self dpos.ne'

theorem corner_sound {r u a K h q : ℕ} (hc : corner r u a K h q = true) :
    val q + val r^3 * (1 + val u * (2 * val K - (spec.alpha : ℝ) * (1 + val a))) ≤ val h := by
  have hr : Lo (val r ^ 3) (lowMul (lsq r) r) := by
    rw [pow_succ]
    exact (exact_lo r).two.mul (exact_lo r)
  have h₁ : Up 1 D := one_eq ▸ exact_up D
  have h₂ : Lo 1 D := one_eq.le
  have h₃ : Lo (spec.alpha : ℝ) damp := damp_eq.le
  have hu := (exact_up q).add ((exact_up r).three.mul (h₁.add
    ((exact_up u).mul ((exact_up K).add (exact_up K)))))
  have hl := (exact_lo h).add (hr.mul ((exact_lo u).mul (h₃.mul (h₂.add (exact_lo a)))))
  have hx := (hu.weaken (of_decide_eq_true hc)).2.trans hl
  linarith only [hx]

theorem bilinear {a b c d m h q t u : ℝ} (ha : 0 < a)
    (ht : a < t) (ht' : t ≤ b) (hu : c < u) (hu' : u ≤ d)
    (hac : q + a^3 * (1 + c * m) ≤ h) (had : q + a^3 * (1 + d * m) ≤ h)
    (hbc : q + b^3 * (1 + c * m) ≤ h) (hbd : q + b^3 * (1 + d * m) ≤ h) :
    q + t^3 * (1 + u * m) ≤ h := by
  have hrow (r : ℝ) (hr : 0 < r) (l : q + r^3 * (1 + c * m) ≤ h)
      (v : q + r^3 * (1 + d * m) ≤ h) : q + r^3 * (1 + u * m) ≤ h := by
    rcases le_total 0 m with hm | hm
    · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu' hm)) (pow_nonneg hr.le _))) v
    · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonpos_right hu.le hm)) (pow_nonneg hr.le _))) l
  have hp := ha.trans ht
  rcases le_total 0 (1+u*m) with hm | hm
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le ht' 3) hm)) (hrow b (hp.trans_le ht') hbc hbd)
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right
      (pow_le_pow_left₀ ha.le ht.le 3) hm)) (hrow a ha hac had)

theorem inside_sound {a b c d h q : ℕ} (hi : inside a b c d h q = true)
    {t u : ℝ} (ha : 0 < val a) (ht : val a < t) (ht' : t ≤ val b)
    (hc : 0 < val c) (hu : val c < u) (hu' : u ≤ val d) (hh : val h ≤ profile u) :
    u * complexResidual certificate spec.alpha profile t u ≤ -val q := by
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨⟨⟨hv,hac⟩,had⟩,hbc⟩,hbd⟩ := hi
  have hb := (ha.trans ht).trans_le ht'
  have hp := hc.trans hu
  have hK := (kernel_le certificate ha ht ht' hc hu.le).trans (short_up a b c ha hb hv).2
  have h0 := bilinear ha ht ht' hu hu' (corner_sound hac) (corner_sound had)
    (corner_sound hbc) (corner_sound hbd)
  have hd : 0 ≤ (spec.alpha : ℝ) := damp_eq ▸ nn damp
  have hl := sub_le_sub (mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) ht.le) hd)
  have hm := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ))
    (mul_le_mul_of_nonneg_left hl hp.le)) (pow_nonneg (ha.trans ht).le 3)
  have hh' := mul_nonneg (pow_nonneg (ha.trans ht).le 6) (profile_nonneg (t*u))
  rw [complexResidual, mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  have he (x y : ℝ) :
      u * (2 * t^3 * (1 / (2 * u) + x - y / 2 * (1+t))) =
      t^3 * (1 + u * (2*x - y * (1+t))) := by field_simp; ring
  rw [he]
  linarith only [h0, hh, hm, hh']

end Stage7C.Dyad
