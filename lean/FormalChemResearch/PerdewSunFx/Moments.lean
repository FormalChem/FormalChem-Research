module

public import FormalChemResearch.PerdewSunFx.Differences

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Polynomial MeasureTheory Real Set

noncomputable section
set_option maxHeartbeats 1500000

@[expose] def weight (t : ℝ) := t^3 * exp (-(2*t))

theorem gamma_moment (n : ℕ) :
    IntegrableOn (fun t : ℝ => weight t * (2*t)^n) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), weight t * (2*t)^n) = (n+3).factorial / (16:ℝ) := by
  have he (t : ℝ) : weight t * (2*t)^n = 2^n * (t^(n+3)*exp (-(2*t))) := by
    unfold weight
    rw [mul_pow,pow_add]
    ring
  simp_rw [he]
  constructor
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ↑(n+3:ℕ)) (b := 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) (n+3)]) zero_lt_one zero_lt_two
    simp only [rpow_natCast,rpow_one,neg_mul] at h
    exact h.const_mul _
  · have h := integral_rpow_mul_exp_neg_mul_Ioi (a := ((n+3:ℕ):ℝ)+1) (r := 2)
      (by positivity) zero_lt_two
    rw [Gamma_nat_eq_factorial,add_sub_cancel_right] at h
    simp only [rpow_natCast] at h
    rw [integral_const_mul,h,rpow_add_one (by norm_num),rpow_natCast,div_pow,one_pow,pow_add]
    field_simp
    ring

@[expose] def multiplier (n k : ℕ) :=
  ((n+3).choose (n-k):ℝ) / k.factorial * (-1)^k

theorem basis_eval (n : ℕ) (t : ℝ) :
    (basis n).eval t = ∑ k ∈ range (n+1), multiplier n k * (2*t)^k := by
  rw [basis,eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_neg,eval_ofNat,eval_X,multiplier]
  rw [show (-2:ℝ)*t = -1*(2*t) by ring,mul_pow]
  ring

private theorem product_expansion (n j : ℕ) (t : ℝ) :
    weight t * (basis n).eval t * (basis j).eval t =
      ∑ k ∈ range (j+1), multiplier j k * (weight t * (basis n).eval t * (2*t)^k) := by
  rw [basis_eval j,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem moment_integrable (n j : ℕ) :
    IntegrableOn (fun t => weight t * (basis n).eval t * (2*t)^j) (Ioi 0) := by
  have he (t : ℝ) : weight t * (basis n).eval t * (2*t)^j =
      ∑ k ∈ range (n+1), multiplier n k * (weight t * (2*t)^(k+j)) := by
    rw [basis_eval,mul_sum,sum_mul]
    exact sum_congr rfl fun k _ => by rw [pow_add]; ring
  simp_rw [he]
  exact integrable_finsetSum _ fun k _ => (gamma_moment (k+j)).1.const_mul _

theorem moment_formula (n j : ℕ) (hj : j ≤ n) :
    (∫ t in Ioi (0:ℝ), weight t * (basis n).eval t * (2*t)^j) =
      (n+3).factorial / (n.factorial:ℝ) * j.factorial / 16 *
        (if j = n then (-1:ℝ)^n else 0) := by
  have he (t : ℝ) : weight t * (basis n).eval t * (2*t)^j =
      ∑ k ∈ range (n+1), multiplier n k * (weight t * (2*t)^(k+j)) := by
    rw [basis_eval,mul_sum,sum_mul]
    exact sum_congr rfl fun k _ => by rw [pow_add]; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (gamma_moment (k+j)).1.const_mul _),
    ← diff_choose n (j+3) j hj,diff,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_const_mul,(gamma_moment (k+j)).2, multiplier,
    show k+j+3 = k+3+j by omega]
  linear_combination (-1:ℝ)^k / 16 * factorial_ratio (Nat.le_of_lt_succ (mem_range.mp hk)) j

theorem product_integrable (n j : ℕ) :
    IntegrableOn (fun t => weight t * (basis n).eval t * (basis j).eval t) (Ioi 0) := by
  simp_rw [product_expansion]
  exact integrable_finsetSum _ fun k _ => (moment_integrable n k).const_mul _

private theorem norm_diagonal (n : ℕ) :
    multiplier n n * ((n+3).factorial / (n.factorial:ℝ) * n.factorial / 16 * (-1:ℝ)^n) =
      ((n:ℝ)+1)*(n+2)*(n+3)/16 := by
  have h : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  rw [multiplier,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,Nat.factorial_succ,
    Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  have e : (-1:ℝ)^(n*2) = 1 := by rw [pow_mul,sq,he]
  ring_nf
  rw [e]
  ring

theorem orthogonal (n j : ℕ) :
    (∫ t in Ioi (0:ℝ), weight t * (basis n).eval t * (basis j).eval t) =
      if n = j then ((n:ℝ)+1)*(n+2)*(n+3)/16 else 0 := by
  wlog hj : j ≤ n generalizing n j
  · have he (t : ℝ) : weight t * (basis n).eval t * (basis j).eval t =
        weight t * (basis j).eval t * (basis n).eval t := by ring
    simp_rw [he]
    rw [this j n (by omega)]
    simp [show n ≠ j by omega,show j ≠ n by omega]
  simp_rw [product_expansion]
  rw [integral_finsetSum _ (fun k _ => (moment_integrable n k).const_mul _)]
  by_cases eq : n = j
  · subst j
    rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · rw [integral_const_mul,moment_formula n n le_rfl]
      simpa using norm_diagonal n
    · intro k hk hkn
      rw [integral_const_mul,moment_formula n k (Nat.le_of_lt_succ (mem_range.mp hk))]
      simp [hkn]
  · simp only [eq,↓reduceIte]
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    rw [integral_const_mul,moment_formula n k (by omega)]
    simp [show k ≠ n by omega]

end
end FormalChemResearch.PerdewSunFx.D128
