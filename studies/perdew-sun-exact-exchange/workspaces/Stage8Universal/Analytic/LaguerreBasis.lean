import Mathlib
import Stage8Universal.Core.IntegerDefs

noncomputable section
namespace Stage8Universal.Laguerre
open Real MeasureTheory Set Finset
set_option maxHeartbeats 1000000

def κ (n : ℕ) : ℝ := (n+1:ℝ)*(n+2:ℝ)*(n+3:ℝ)

def coeff (n j : ℕ) : ℝ :=
  κ n * n.choose j * (-1)^j / (j+3).factorial

def L (n : ℕ) (t : ℝ) := ∑ j ∈ range (n+1), coeff n j * t^j

theorem κ_factorial (n : ℕ) : κ n * n.factorial = ((n+3).factorial:ℝ) := by
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  unfold κ
  push_cast
  ring

theorem coeff_eq {n j : ℕ} (h : j ≤ n) :
    coeff n j = ((n+3).choose (j+3):ℝ) * (-1)^j / j.factorial := by
  have h1 := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_factorial_mul_factorial h)
  have h2 := congrArg Nat.cast (α := ℕ) (β := ℝ)
    (Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right h 3))
  rw [Nat.add_sub_add_right] at h2
  push_cast at h1 h2
  have hj : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : ((j+3).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hd : ((n-j).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold coeff
  field_simp
  apply mul_right_cancel₀ hd
  linear_combination κ n * h1 - h2 + κ_factorial n

def diff (n a k : ℕ) :=
  ∑ j ∈ range (n+1), (n.choose j:ℝ) * ((-1:ℝ)^j * (a+j).choose k)

private theorem diff_eq (n a k : ℕ) (hk : k ≤ n) :
    diff n a k = if k = n then (-1:ℝ)^n else 0 := by
  induction n generalizing k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; simp [diff]
  | succ n ih =>
    unfold diff
    rw [sum_choose_succ_mul (fun j _ => (-1:ℝ)^j * (a+j).choose k), ← sum_add_distrib]
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.zero_ne_add_one, ↓reduceIte]
      apply sum_eq_zero
      intro i _
      ring
    | succ k =>
      have e := ih k (by omega)
      rw [show (if k+1 = n+1 then (-1:ℝ)^(n+1) else 0) =
        -(if k = n then (-1:ℝ)^n else 0) by by_cases he : k = n <;> simp [pow_succ,he], ← e]
      unfold diff
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.cast_add]
      ring

theorem moment (n : ℕ) :
    (∫ t in Ioi (0:ℝ), t^n * exp (-t)) = (n.factorial:ℝ) := by
  simpa [Real.rpow_natCast, Gamma_nat_eq_factorial] using
    (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (r := 1) (by positivity) one_pos)

theorem moment_int (n : ℕ) :
    IntegrableOn (fun t : ℝ => t^n * exp (-t)) (Ioi 0) := by
  by_contra h
  have e := moment n
  rw [integral_undef h] at e
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:ℝ) ≠ 0) e.symm

def weighted (n k : ℕ) (t : ℝ) := L n t * (t^(3+k) * exp (-t))

theorem weighted_int (n k : ℕ) : IntegrableOn (weighted n k) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), weighted n k t) = κ n * k.factorial * diff n (3+k) k := by
  have e : weighted n k = fun t => ∑ j ∈ range (n+1),
      coeff n j * (t^(j+3+k) * exp (-t)) := by
    funext t
    simp only [weighted, L, Finset.sum_mul, pow_add, mul_assoc]
  have hi (j : ℕ) := (moment_int (j+3+k)).const_mul (coeff n j)
  rw [e]
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j, diff, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, moment, coeff,
    ← Nat.add_choose_mul_factorial_mul_factorial (j+3) k, show 3+k+j = j+3+k by omega]
  push_cast
  have hj : ((j+3).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

def product (n k : ℕ) (t : ℝ) := L n t * L k t * (t^3 * exp (-t))

private theorem orthogonal_aux (n k : ℕ) (hk : k ≤ n) :
    IntegrableOn (product n k) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), product n k t) = if n = k then κ n else 0 := by
  have e : product n k = fun t => ∑ j ∈ range (k+1), coeff k j * weighted n j t := by
    funext t
    simp only [product, L, weighted, Finset.mul_sum, Finset.sum_mul, pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hi (j : ℕ) := (weighted_int n j).1.const_mul (coeff k j)
  rw [e]
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  have hz (j : ℕ) (h : j < n) :
      (∫ t in Ioi (0:ℝ), coeff k j * weighted n j t) = 0 := by
    rw [integral_const_mul, (weighted_int n j).2, diff_eq _ _ _ h.le, ite_eq_right h.ne]
    ring
  rcases hk.eq_or_lt with h|h
  · subst k
    rw [sum_eq_single_of_mem n (mem_range.mpr (by omega)) (fun j hj hjn =>
      hz j (by have := mem_range.mp hj; omega)), integral_const_mul, (weighted_int n n).2,
      diff_eq _ _ _ le_rfl, ite_eq_left rfl, ite_eq_left rfl, coeff_eq le_rfl, Nat.choose_self,
      Nat.cast_one, one_mul]
    have hj : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
    ring_nf
    simp
  · rw [ite_eq_right h.ne']
    exact sum_eq_zero fun j hj => hz j (by have := mem_range.mp hj; omega)

theorem orthogonal (n k : ℕ) :
    IntegrableOn (product n k) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), product n k t) = if n = k then κ n else 0 := by
  rcases le_or_gt k n with h|h
  · exact orthogonal_aux n k h
  have e : product n k = product k n := by funext t; unfold product; rw [mul_comm (L n t)]
  rw [e, ite_eq_right h.ne]
  simpa only [ite_eq_right h.ne'] using orthogonal_aux k n h.le

def series : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | i, c::cs, t => c * L i t + series (i+1) cs t

theorem cross {i j : ℕ} (h : i < j) (cs : List ℤ) :
    IntegrableOn (fun t => L i t * series j cs t * (t^3 * exp (-t))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), L i t * series j cs t * (t^3 * exp (-t))) = 0 := by
  induction cs generalizing j with
  | nil => simp [series]
  | cons c cs ih =>
    obtain ⟨hi,he⟩ := ih (j := j+1) (by omega)
    have eq : (fun t => L i t * series j (c::cs) t * (t^3 * exp (-t))) =
        fun t => c * product i j t + L i t * series (j+1) cs t * (t^3 * exp (-t)) := by
      funext t; rw [series]; unfold product; ring
    have hi' := (orthogonal i j).1.const_mul (c:ℝ)
    rw [eq]
    exact ⟨hi'.add hi, by rw [integral_add hi' hi, integral_const_mul, (orthogonal i j).2,
      ite_eq_right h.ne, he, mul_zero, add_zero]⟩

theorem series_norm (i : ℕ) (cs : List ℤ) :
    IntegrableOn (fun t => series i cs t ^ 2 * (t^3 * exp (-t))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), series i cs t ^ 2 * (t^3 * exp (-t))) = (Core.normNum i cs:ℝ) := by
  induction cs generalizing i with
  | nil => simp [series, Core.normNum]
  | cons c cs ih =>
    obtain ⟨hi,he⟩ := ih (i+1)
    obtain ⟨hx,hz⟩ := cross (Nat.lt_succ_self i) cs
    have ha := (orthogonal i i).1.const_mul ((c:ℝ)^2)
    have hb := hx.const_mul (2*(c:ℝ))
    have eq : (fun t => series i (c::cs) t ^ 2 * (t^3 * exp (-t))) = fun t =>
        (c:ℝ)^2 * product i i t + 2*c*(L i t * series (i+1) cs t * (t^3 * exp (-t))) +
        series (i+1) cs t ^ 2 * (t^3 * exp (-t)) := by
      funext t; rw [series]; unfold product; ring
    rw [eq]
    refine ⟨(ha.add hb).add hi, ?_⟩
    rw [integral_add _ hi, integral_add ha hb, he, integral_const_mul,
      integral_const_mul, hz, (orthogonal i i).2, ite_eq_left rfl, Core.normNum]
    · unfold κ
      push_cast
      have habs : (c.natAbs:ℝ) = |(c:ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [habs, sq_abs]
      ring
    · exact ha.add hb

def feature (cs : List ℤ) (t : ℝ) := t * exp (-t) * series 0 cs (2*t) / 10^22

theorem feature_norm (cs : List ℤ) :
    (∫ t in Ioi (0:ℝ), t * feature cs t ^ 2) = (Core.normNum 0 cs:ℝ)/(16*10^44) := by
  have e := integral_comp_mul_left_Ioi (fun x => series 0 cs x ^ 2 * (x^3 * exp (-x))) 0
    (b := 2) (by norm_num)
  rw [mul_zero, (series_norm 0 cs).2, smul_eq_mul] at e
  have eq : (fun t => t * feature cs t ^ 2) = fun t =>
      (series 0 cs (2*t) ^ 2 * ((2*t)^3 * exp (-(2*t)))) / (8*10^44) := by
    funext t
    unfold feature
    rw [show -(2*t) = -t + -t by ring, Real.exp_add]
    ring
  rw [eq, integral_div, e]
  ring

def total (wd : ℕ) : List Core.Factor → ℝ
  | [] => 0
  | f :: fs => (f.weight:ℝ)/wd * (∫ t in Ioi (0:ℝ), t * feature f.coeff t ^ 2) + total wd fs

theorem total_eq (wd : ℕ) (fs : List Core.Factor) :
    total wd fs = (Core.energy fs:ℝ) / Core.energyDen wd := by
  induction fs with
  | nil => simp [total, Core.energy]
  | cons f fs ih =>
    rw [total, feature_norm, ih, Core.energy, Core.energyDen]
    push_cast
    ring

end Stage8Universal.Laguerre
