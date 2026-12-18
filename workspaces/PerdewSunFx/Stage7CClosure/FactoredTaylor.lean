import Stage7CClosure.FactoredEval
import Stage7CClosure.SignedContact

noncomputable section
namespace Stage7C.Factored
open Signed
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def phaseCoeff (f : Family) (m i j b : ℕ) :=
  if j%4 < 2 then coeffTerm f m i j b else -coeffTerm f m i j b

open Complex in
theorem rotate_power (x y c : ℝ) (j : ℕ) :
    (((x : ℂ) - y * I) * exp (c * I) * I^j).re =
    let v := (if j%2 == 1 then second else first) (Real.cos c) (Real.sin c) x y
    if j%4 < 2 then v else -v := by
  have h : I^j = I^(j%4) := by
    conv => lhs; rw [← Nat.mod_add_div j 4,pow_add,pow_mul,I_pow_four,one_pow,mul_one]
  rw [h,exp_mul_I,← ofReal_cos,← ofReal_sin]
  have e : j%2 = j%4%2 := by omega
  rw [e]
  have hl : j%4 < 4 := Nat.mod_lt _ (by decide)
  generalize j%4 = k at *
  interval_cases k <;>
    norm_num [first,second,pow_succ,-Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

open Complex in
theorem wave_error (f : Family) (m i b n : ℕ) {t r : ℝ}
    (hd : |displacement m t| ≤ r) (hs : (f.freq b:ℝ)*r / (n+1:ℝ) ≤ 1/2) :
    |wave f i b t - ∑ j : Fin n, phaseCoeff f m i j.val b * displacement m t ^ j.val| ≤
      (((((unpack (f.table b) false i).natAbs + (unpack (f.table b) true i).natAbs) *
        f.freq b ^ n : ℕ) : ℝ) * r^n * 2) / (2^116 * n.factorial) := by
  let x := coord f i b false
  let y := coord f i b true
  let k : ℝ := f.freq b
  let c := val m*k
  let d := displacement m t
  let p := ((x:ℂ) - y*I)*exp (c*I)
  let z := ((k*d:ℝ):ℂ)*I
  have hz : ‖z‖ ≤ k*r := by
    simp only [z,norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ k by unfold k; positivity)]
    exact mul_le_mul_of_nonneg_left hd (by unfold k; positivity)
  have hp : ‖p‖ ≤ |x|+|y| := by
    simp only [p,norm_mul,norm_exp_ofReal_mul_I,mul_one]
    simpa only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] using
      norm_sub_le (x:ℂ) (y*I)
  have hw : wave f i b t = (p * exp z).re := by
    rw [show p * exp z = ((x:ℂ) - y*I)*exp (((c+k*d:ℝ):ℂ)*I) by
      rw [ofReal_add,add_mul,exp_add,← mul_assoc]]
    rw [show c+k*d = -(k/8*Real.log t) by unfold c d displacement; ring,
        exp_mul_I,← ofReal_cos,← ofReal_sin,Real.cos_neg,Real.sin_neg]
    simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,sub_re,sub_im,I_re,I_im]
    change Real.cos (k/8*Real.log t) * x - Real.sin (k/8*Real.log t) * y = _
    ring
  have hc (j : ℕ) : (p * (z^j / (j.factorial:ℂ))).re =
      phaseCoeff f m i j b * d^j := by
    rw [show p * (z^j / (j.factorial:ℂ)) = (p * I^j) * ((↑((k*d)^j / (j.factorial:ℝ))):ℂ) by
      simp only [z,mul_pow,ofReal_div,ofReal_mul,ofReal_pow,ofReal_natCast]; ring,
      mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    unfold p
    rw [rotate_power]
    unfold phaseCoeff coeffTerm rotated
    dsimp only [x,y,c,k]
    split <;> ring
  have he := Complex.exp_bound' (n := n) (x := z) ((div_le_div_of_nonneg_right hz
    (by positivity : (0:ℝ) ≤ (n.succ:ℝ))).trans (by simpa [k] using hs))
  have h := (abs_re_le_norm (p*(exp z - ∑ j ∈ Finset.range n, z^j / (j.factorial:ℂ))))
  rw [norm_mul,mul_sub,sub_re,← hw,Finset.mul_sum,Complex.re_sum,Finset.sum_range] at h
  simp only [hc] at h
  refine h.trans ((mul_le_mul hp (he.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity))
      (by norm_num))) (norm_nonneg _) (by positivity)).trans_eq ?_)
  simp only [x,y,coord,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^116),k]
  push_cast
  simp only [Nat.cast_natAbs,Int.cast_abs]
  ring

end Stage7C.Factored
