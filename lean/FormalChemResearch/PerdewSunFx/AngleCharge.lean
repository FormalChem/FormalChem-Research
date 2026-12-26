module

public import FormalChemResearch.PerdewSunFx.AngleDefect

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis
open Complex
noncomputable section

private theorem charge_limit (e : PanelEdge) (a b : Pair) :
    61*131072 + (radius e:ℝ) * ‖asC a + asC b‖ ≤
      32768*((244 + (radius e * ((a.1+b.1).natAbs + (a.2+b.2).natAbs) + 32767)/32768:ℕ):ℝ) := by
  have h : ‖asC a + asC b‖ ≤ (((a.1+b.1).natAbs + (a.2+b.2).natAbs:ℕ):ℝ) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    simp [asC]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_
  exact_mod_cast (show 61*131072 + radius e * ((a.1+b.1).natAbs + (a.2+b.2).natAbs) ≤
      32768*(244 + (radius e * ((a.1+b.1).natAbs + (a.2+b.2).natAbs) + 32767)/32768) by omega)

theorem charged (e : PanelEdge) (xs : List Pair) (hx : xs.length = 61)
    (hc : |(center e:ℝ)| ≤ 32768) {t u : ℝ} (ht : |t| ≤ 1)
    (hu : 32768*u = center e + radius e*t) :
    let ys := sweep e (0,0) xs
    ‖rightFactor (32768*u)*sumAt xs t - leftFactor (32768*u)*sumAt ys t‖ ≤
      32768*stepCharge e xs ys := by
  let ys := sweep e (0,0) xs
  let a := sample xs 60
  let b := sample ys 60
  let err := rightFactor (center e)*sumAt xs t + radius e*I *
        (sumAt ((0,0)::xs) t + sumAt ((0,0)::ys) t) - leftFactor (center e)*sumAt ys t
  let last : ℂ := radius e * I * (asC a + asC b) * (t:ℂ)^61
  have h : rightFactor (32768*u)*sumAt xs t - leftFactor (32768*u)*sumAt ys t = err + last := by
    unfold err last a b rightFactor leftFactor
    rw [hu,lagged,lagged]
    push_cast
    ring
  have hl : ‖last‖ ≤ radius e * ‖asC a + asC b‖ := by
    unfold last
    rw [norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_natCast,norm_pow,norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht)
  dsimp only
  rw [h]
  exact (norm_add_le err last).trans
    ((add_le_add (step_sum e xs hx hc ht) hl).trans (charge_limit e a b))

@[expose] def turn (u : ℝ) := Complex.exp (((2*Real.arctan u:ℝ):ℂ)*I)

theorem turn_eq (u : ℝ) :
    leftFactor (32768*u)*turn u = rightFactor (32768*u) := by
  have hs : Real.sin (Real.arctan u) = u*Real.cos (Real.arctan u) := by
    rw [Real.sin_arctan,Real.cos_arctan]
    ring
  have h := Real.sin_sq_add_cos_sq (Real.arctan u)
  rw [hs] at h
  apply Complex.ext <;>
    simp only [leftFactor,rightFactor,turn,Complex.mul_re,Complex.sub_re,Complex.add_re,
      Complex.mul_im,Complex.sub_im,Complex.add_im,I_re,I_im,ofReal_re,ofReal_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_two_mul,
      Real.sin_two_mul,hs] <;> norm_num
  · linear_combination 65536*h
  · ring

end
end Axis

end FormalChemResearch.PerdewSunFx.D128
