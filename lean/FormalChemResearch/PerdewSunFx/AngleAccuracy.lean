module

public import FormalChemResearch.PerdewSunFx.AngleCharge

public import FormalChemResearch.PerdewSunFx.RadialDefect

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis
open Complex
noncomputable section

theorem propagated (e : PanelEdge) (hc : |(center e:ℝ)| ≤ 32768)
    {t u : ℝ} (ht : |t| ≤ 1) (hu : 32768*u = center e + radius e*t) (k : ℕ) :
    ‖2^79*turn u^k - sumAt (rotateRows e k).1 t‖ ≤ (rotateRows e k).2 := by
  induction k with
  | zero =>
    have hz (i : ℕ) : sample (List.replicate 60 (0,0)) i = (0,0) := by
      rw [sample,List.getElem?_replicate]; split <;> rfl
    have hs (i : ℕ) : sample (rotateRows e 0).1 (i+1) = (0,0) := hz i
    have hf : sample (rotateRows e 0).1 0 = (2^79,0) := rfl
    rw [sumAt,sum_range_succ' _ 60]
    simp only [hs,hf,asC,Int.cast_zero,Int.cast_pow,Int.cast_ofNat,zero_mul,add_zero,
      pow_zero,mul_one,sum_const_zero,zero_add,sub_self,norm_zero]
    positivity
  | succ n ih =>
    let xs := (rotateRows e n).1
    let ys := sweep e (0,0) xs
    let L := leftFactor (32768*u)
    let R := rightFactor (32768*u)
    have hl : 32768 ≤ ‖L‖ := left_lower _
    have hd : L * (2^79*turn u^(n+1) - sumAt ys t) =
        R*(2^79*turn u^n - sumAt xs t) + (R*sumAt xs t - L*sumAt ys t) := by
      rw [pow_succ]
      have hh : L*turn u = R := turn_eq _
      linear_combination (2^79*turn u^n)*hh
    have h := charged e xs (rows_length e n) hc ht hu
    apply le_of_mul_le_mul_left _ (by linarith : 0 < ‖L‖)
    change ‖L‖*‖2^79*turn u^(n+1)-sumAt ys t‖ ≤
      ‖L‖*((↑((rotateRows e n).2 + stepCharge e xs ys):ℝ))
    rw [← norm_mul,hd,Nat.cast_add,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (h.trans
      (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))))
    rw [norm_mul,show ‖R‖ = ‖L‖ from (factor_norm _).symm]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

@[expose] def imaginary (e : PanelEdge) (k : ℕ) :=
  (rotateRows e (k+1)).1.map Prod.snd

theorem im_sum (xs : List Pair) (t : ℝ) :
    (sumAt xs t).im = val (xs.map Prod.snd) t := by
  rw [sumAt,Complex.im_sum,val]
  refine sum_congr rfl fun i _ => ?_
  rw [← ofReal_pow,mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
  simp [asC,sample,read]
  left; cases xs[i]? <;> rfl

theorem frequency_power (e : PanelEdge) (ok : angleOK e = true)
    (hc : |(center e:ℝ)| ≤ 32768) {t u : ℝ} (ht : |t| ≤ 1)
    (hu : 32768*u = center e + radius e*t) {k : ℕ} (hk : k < 258) :
    |harmonic (k+1) u - val (imaginary e k) t / 2^79| ≤ 100000/2^79 := by
  have hm : (turn u^(k+1)).im = harmonic (k+1) u := by
    rw [turn,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]
    rfl
  have h := (abs_im_le_norm _).trans (propagated e hc ht hu (k+1))
  rw [sub_im,im_sum,mul_im,hm] at h
  simp only [show ((2:ℂ)^79).re = (2:ℝ)^79 by norm_num,show ((2:ℂ)^79).im = 0 by norm_num,zero_mul,add_zero] at h
  rw [← mul_div_cancel_right₀ (harmonic _ _) (by positivity : (2:ℝ)^79 ≠ 0),
    ← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^79),mul_comm (harmonic _ _)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [angleOK,decide_eq_true_eq] at ok
  exact h.trans (by exact_mod_cast (charge_mono e (show k+1 ≤ 258 by omega)).trans ok)
end
end Axis

end FormalChemResearch.PerdewSunFx.D128
