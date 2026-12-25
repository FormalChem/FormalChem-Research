module

public import FormalChemResearch.PerdewSunFx.Laguerre
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section
namespace FormalChemResearch.PerdewSunFx.D128

open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

@[expose] def damped (w : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (t:ℂ)^n * Complex.exp ((w*Complex.I-1)*t)

theorem damped_norm (w : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖damped w n t‖ = t^n * exp (-t) := by
  simp [damped,Complex.norm_exp,abs_of_nonneg ht]

theorem damped_integrable (w : ℝ) (n : ℕ) : IntegrableOn (damped w n) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := n)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one
  simp only [rpow_natCast,rpow_one] at hi
  apply hi.mono' (by unfold damped; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (damped_norm w n (le_of_lt ht)).le

theorem laplace_moment (w : ℝ) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), damped w n t) = (n.factorial:ℂ) / (1-w*Complex.I)^(n+1) := by
  let z := (w:ℂ)*Complex.I-1
  have hz : z.re < 0 := by simp [z]
  have hne : z ≠ 0 := fun e => by simp [e] at hz
  rw [show 1-(w:ℂ)*Complex.I = -z by unfold z; ring]
  induction n with
  | zero =>
    simp only [damped,pow_zero,one_mul]
    rw [integral_exp_mul_complex_Ioi hz]
    simp [div_eq_mul_inv]
  | succ n ih =>
    let d := fun t => ((n:ℂ)+1)*damped w n t + z*damped w (n+1) t
    have hd (t : ℝ) : HasDerivAt (damped w (n+1)) (d t) t := by
      have hi := (hasDerivAt_id' t).ofReal_comp
      convert! (hi.pow (n+1)).mul (hi.const_mul z).cexp using 1
      simp [damped,d,z]
      ring
    have hi : IntegrableOn d (Ioi 0) :=
      ((damped_integrable w n).const_mul _).add ((damped_integrable w (n+1)).const_mul _)
    have ht : Tendsto (damped w (n+1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact (tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1)).congr'
        ((eventually_ge_atTop 0).mono fun t e => (damped_norm w _ e).symm)
    have e := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi ht
    unfold d at e
    rw [integral_add ((damped_integrable w n).const_mul _)
      ((damped_integrable w (n+1)).const_mul _),integral_const_mul,integral_const_mul,ih,
      show damped w (n+1) 0 = 0 by simp [damped],sub_zero] at e
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ _ (n+1)]
    field_simp at e ⊢
    linear_combination e

theorem sine_moment (w : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t^n*exp (-t)*sin (w*t)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t^n*exp (-t)*sin (w*t)) =
      ((n.factorial:ℂ) / (1-w*Complex.I)^(n+1)).im := by
  have he (t : ℝ) : t^n*exp (-t)*sin (w*t) = RCLike.im (damped w n t) := by
    unfold damped
    rw [← Complex.ofReal_pow]
    rw [RCLike.im_eq_complex_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.exp_im]
    simp [mul_assoc]
  simp_rw [he]
  exact ⟨(damped_integrable w n).im, (integral_im (damped_integrable w n)).trans
    (by rw [laplace_moment]; rfl)⟩

end
end FormalChemResearch.PerdewSunFx.D128
