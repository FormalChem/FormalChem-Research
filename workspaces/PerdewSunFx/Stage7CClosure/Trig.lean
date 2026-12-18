import Stage7CClosure.Enclosure

noncomputable section
namespace Stage7C.Reflect
open PerdewSunSchurPSD.MellinInterval
open Stage7C.Dyad

set_option exponentiation.threshold 1024

def lowerCos (i : ℕ) := cosine i - 2

theorem lowerCos_ok : each (fun i =>
    decide (lowerCos (i+1)^2 ≤ (2*D + lowerCos i)*D)) 80 = true := by decide +kernel

theorem lowerCos_le (i : ℕ) (hi : i ≤ 80) : val (lowerCos i) ≤ Real.sqrtTwoAddSeries 0 i := by
  induction i with
  | zero =>
    have h : lowerCos 0 = 0 := by decide +kernel
    simp [h,val,Real.sqrtTwoAddSeries]
  | succ i ih =>
    have h := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true (each_lt lowerCos_ok hi))
    push_cast at h
    rw [Real.sqrtTwoAddSeries]
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ (add_le_add (le_refl 2) (ih (by omega)))
    have hd := dpos
    unfold val
    field_simp
    linarith only [h]

def upperPi := 4591442807048218921384805199743311128454155024428

set_option maxRecDepth 8192 in
theorem pi_bound : NHas ⟨piLo / 2^192,upperPi⟩ Real.pi := by
  constructor
  · refine le_trans ?_ pi_le
    have h := down_spec piLo (2^192)
    norm_num [val,D,R,Q] at h ⊢
    linarith only [h]
  · apply le_of_lt
    apply Real.pi_upper_bound_start 80
    · rw [Nat.cast_zero,zero_div]
      refine le_trans ?_ (lowerCos_le 80 le_rfl)
      have h : lowerCos 80 = 18347988927920572092886567162416695526372519913330760862172296206334159636376690879256911774167127421775774 := by decide +kernel
      rw [h]
      norm_num [val, D, R, Q,upperPi]
    · norm_num [R, Q, upperPi]

def factor (n : ℕ) : ℝ := if n % 2 = 0 then (-1:ℝ)^(n/2) else 0

theorem i_re (n : ℕ) : (Complex.I^n).re = factor n := by
  rw [← Nat.mod_add_div n 2, pow_add, pow_mul, Complex.I_sq]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rw [Nat.mod_add_div]
  rcases h with h | h <;> simp [factor, h, ← Complex.ofReal_neg, ← Complex.ofReal_one,
    ← Complex.ofReal_pow]

theorem cos_error {x : ℝ} (h : |x| ≤ 1) :
    |Real.cos x - ∑ i : Fin 32, factor i.val * x ^ i.val / (i.val.factorial:ℝ)| ≤ |x|^32 := by
  have he := Complex.exp_bound (x := (x:ℂ)*Complex.I) (by simpa using h) (by decide : 0 < 32)
  have hr := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re, Complex.exp_mul_I, Complex.re_sum, Finset.sum_range] at hr
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,zero_mul,
    sub_zero, add_zero, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re, i_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one] at hr
  simp_rw [mul_comm (factor _)]
  refine hr.trans ?_
  exact mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])

namespace Encl

def circle : Encl Real.pi := ofN pi_bound

def cosSum {x : ℝ} (a : Encl x) : Encl (∑ i : Fin 32,
    factor i.val * x ^ i.val / (i.val.factorial:ℝ)) :=
  total (f := fun i : Fin 32 => factor i.val * x ^ i.val / (i.val.factorial:ℝ)) fun i =>
    let f : Encl (factor i.val) :=
      if h : i.val % 2 = 0 then (one.neg.pow (i.val/2)).eqv (by rw [factor,ite_eq_left h])
      else zero.eqv (by rw [factor,ite_eq_right h])
    (f.mul (a.pow i.val)).div (nat i.val.factorial)

set_option maxRecDepth 8192 in
def cosine {x : ℝ} (a : Encl x) : Encl (Real.cos x) :=
  let b := a.div (nat (2^16))
  let e := b.absVal.pow 32
  let z := cosSum b
  ⟨doubleCos (z.box.inflate e.box.norm.p).norm 16,
    z.ok && e.ok && b.absVal.ok && decide (b.absVal.box.p.hi ≤ Q), by
      intro h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have hb := (b.absVal.sound h.1.2).2.trans (sub_le_self _ (R_nonneg _))
      have ht := hb.trans (R_le h.2)
      rw [R,div_self QRpos.ne'] at ht
      have he := (e.sound h.1.1.2).posPart
      rw [max_eq_left (by positivity)] at he
      have hz := doubleCos_has ((z.sound h.1.1.1).inflate he (cos_error ht)).norm 16
      rw [show (2:ℝ)^16 * (x / ((2^16:ℕ):ℝ)) = x by norm_num; ring] at hz
      exact hz⟩

def sine {x : ℝ} (a : Encl x) : Encl (Real.sin x) :=
  ((circle.div two).sub a).cosine.eqv (Real.cos_pi_div_two_sub _)

end Encl
end Stage7C.Reflect
