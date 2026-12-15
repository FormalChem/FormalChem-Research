import PerdewSunSchurPSD.M1ContactBridge
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Polynomial

/-! Degree-`d` half-integer Laguerre dictionary `d! L_d^{(1/2)}` for **all** `d`, replacing the
frozen `hermiteLaguerre` truncation (which returns `0` from `d = 5` on). -/
namespace PerdewSunSchurPSD6

def lagPair : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, C (3 / 2) - X)
  | (n + 1) =>
    let p := lagPair n
    (p.2,
      (C (2 * ((n : ℝ) + 1) + 3 / 2) - X) * p.2 -
        C (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1 / 2)) * p.1)

def lag (d : ℕ) : ℝ[X] := (lagPair d).1

@[simp] theorem lag_zero : lag 0 = 1 := rfl

@[simp] theorem lag_one : lag 1 = C (3 / 2) - X := rfl

theorem lagPair_fst (n : ℕ) : (lagPair n).1 = lag n := rfl

theorem lagPair_snd (n : ℕ) : (lagPair n).2 = lag (n + 1) := by
  unfold lag
  cases n with
  | zero => rfl
  | succ m => rfl

theorem lag_step (n : ℕ) :
    lag (n + 2) =
      (C (2 * ((n : ℝ) + 1) + 3 / 2) - X) * lag (n + 1) -
        C (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1 / 2)) * lag n := by
  have h1 : lag (n + 2) = (lagPair (n + 1)).2 := rfl
  have h2 : (lagPair (n + 1)).2 =
      (C (2 * ((n : ℝ) + 1) + 3 / 2) - X) * (lagPair n).2 -
        C (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1 / 2)) * (lagPair n).1 := rfl
  rw [h1, h2, lagPair_fst, lagPair_snd]

theorem lag_compat (d : ℕ) (hd : d ≤ 4) (z : ℝ) :
    (lag d).eval z = PerdewSunSchurPSD.hermiteLaguerre d z := by
  interval_cases d <;> norm_num [lag, lagPair, PerdewSunSchurPSD.hermiteLaguerre] <;> ring

theorem lag_natDegree_le : ∀ d : ℕ, (lag d).natDegree ≤ d
  | 0 => by simp [lag, lagPair]
  | 1 => by
    rw [lag_one]
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_C, natDegree_X]
    simp
  | (n + 2) => by
    rw [lag_step n]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : (lag (n + 1)).natDegree ≤ n + 1 := lag_natDegree_le (n + 1)
      have hc : (C (2 * ((n : ℝ) + 1) + 3 / 2) - X : ℝ[X]).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans ?_
        rw [natDegree_C, natDegree_X]
        simp
      refine (natDegree_mul_le (p := C (2 * ((n : ℝ) + 1) + 3 / 2) - X)
        (q := lag (n + 1))).trans ?_
      omega
    · have h0 : (lag n).natDegree ≤ n := lag_natDegree_le n
      refine (natDegree_mul_le (p := C (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1 / 2)))
        (q := lag n)).trans ?_
      rw [natDegree_C]
      omega

def lagAbs (d : ℕ) : ℝ := ∑ k ∈ Finset.range (d + 1), |(lag d).coeff k|

theorem lagAbs_nonneg (d : ℕ) : 0 ≤ lagAbs d :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lag_coeff_abs_le (d : ℕ) (k : ℕ) : |(lag d).coeff k| ≤ lagAbs d := by
  rcases lt_or_ge k (d + 1) with h | h
  · exact Finset.single_le_sum (f := fun k => |(lag d).coeff k|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.mpr h)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (lag_natDegree_le d) (Nat.lt_of_succ_le h))]
    simpa using lagAbs_nonneg d

theorem lag_eval_eq_sum (d : ℕ) (z : ℝ) :
    (lag d).eval z = ∑ k ∈ Finset.range (d + 1), (lag d).coeff k * z ^ k :=
  Polynomial.eval_eq_sum_range' (p := lag d) (n := d + 1)
    (Nat.lt_succ_of_le (lag_natDegree_le d)) z

theorem lag_eval_abs_le (d : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |(lag d).eval z| ≤ lagAbs d := by
  rw [lag_eval_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul, abs_pow]
  calc |(lag d).coeff k| * |z| ^ k ≤ |(lag d).coeff k| * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hz) (abs_nonneg _)
    _ = |(lag d).coeff k| := mul_one _

theorem lag_eval_abs_le_mul (d : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    |(lag d).eval z| ≤ lagAbs d * z ^ d := by
  rw [lag_eval_eq_sum, lagAbs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k ≤ d := by
    have := Finset.mem_range.mp hk
    omega
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ z)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hk') (abs_nonneg _)

/-- Positive-coefficient monomial majorant of `lag d`: the Taylor polynomial of the coefficient
moduli, evaluated at `x`. -/
def lagAbsPoly (d : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), |(lag d).coeff k| * x ^ k

theorem lagAbsPoly_nonneg (d : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lagAbsPoly d x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx _)

/-- The monomial majorant dominates the absolute value of the Laguerre polynomial on `x ≥ 0`. -/
theorem lag_eval_abs_le_lagAbsPoly (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(lag d).eval x| ≤ lagAbsPoly d x := by
  rw [lag_eval_eq_sum, lagAbsPoly]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hx]

/-- Each monomial `x^k e^{-x}` with `k ≤ x` is antitone: `d/dx (x^k e^{-x}) = (k - x) x^{k-1}
e^{-x} ≤ 0`.  Proved in logarithmic form, `k log (y/x) ≤ k (y/x - 1) ≤ x (y/x - 1) = y - x`. -/
theorem pow_mul_exp_antitoneOn (k : ℕ) :
    AntitoneOn (fun x : ℝ => x ^ k * Real.exp (-x)) (Set.Ici (k : ℝ)) := by
  intro x hx y hy hxy
  have hkx : (k : ℝ) ≤ x := hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero, one_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by linarith) hkx
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hx0 hxy
  have hyx : (0 : ℝ) < y / x := div_pos hy0 hx0
  have hone : (1 : ℝ) ≤ y / x := (one_le_div hx0).mpr hxy
  have hnonneg : (0 : ℝ) ≤ y / x - 1 := by linarith
  have hmain : Real.log ((y / x) ^ k) ≤ y - x := by
    rw [Real.log_pow]
    have h1 : (k : ℝ) * Real.log (y / x) ≤ (k : ℝ) * (y / x - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hyx) hk0
    have h2 : (k : ℝ) * (y / x - 1) ≤ x * (y / x - 1) :=
      mul_le_mul_of_nonneg_right hkx hnonneg
    have h3 : x * (y / x - 1) = y - x := by field_simp
    linarith
  have hle : (y / x) ^ k ≤ Real.exp (y - x) := by
    rw [← Real.exp_log (pow_pos hyx k)]
    exact Real.exp_le_exp.mpr hmain
  have hsplit : y ^ k = x ^ k * (y / x) ^ k := by
    rw [← mul_pow, mul_div_cancel₀ y hx0.ne']
  calc y ^ k * Real.exp (-y) = x ^ k * (y / x) ^ k * Real.exp (-y) := by rw [hsplit]
    _ ≤ x ^ k * Real.exp (y - x) * Real.exp (-y) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hle (pow_nonneg hx0.le k)
    _ = x ^ k * Real.exp (-x) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- **Exponential decay of the monomial majorant.**  Beyond `x = 2d + 1` every monomial term
`|coeff k| x^k e^{-x}` with `k ≤ d` is antitone, so the whole majorant decays exponentially. -/
theorem lagAbsPoly_exp_antitoneOn (d : ℕ) :
    AntitoneOn (fun x => lagAbsPoly d x * Real.exp (-x)) (Set.Ici (2 * (d : ℝ) + 1)) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x :=
    le_trans (by have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith) hx
  have e (z : ℝ) : lagAbsPoly d z * Real.exp (-z) =
      ∑ k ∈ Finset.range (d + 1), |(lag d).coeff k| * (z ^ k * Real.exp (-z)) := by
    rw [lagAbsPoly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  change lagAbsPoly d y * Real.exp (-y) ≤ lagAbsPoly d x * Real.exp (-x)
  rw [e x, e y]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ d := by
    have := Finset.mem_range.mp hk
    omega
  have hkx : (k : ℝ) ≤ x := by
    have h1 : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
    have hxd : (d : ℝ) ≤ x := by
      have h' : (2 * (d : ℝ) + 1) ≤ x := hx
      linarith
    linarith
  exact mul_le_mul_of_nonneg_left
    (pow_mul_exp_antitoneOn k hkx (le_trans hkx hxy) hxy) (abs_nonneg _)

theorem lagAbs_decay (d : ℕ) {x : ℝ} (hx : (2 * d + 1 : ℝ) ≤ x) :
    |(lag d).eval x| ≤ lagAbs d * x ^ d := by
  have h1 : (1 : ℝ) ≤ x := by
    have : (0:ℝ) ≤ 2 * d := by positivity
    linarith
  exact lag_eval_abs_le_mul d h1

end PerdewSunSchurPSD6
