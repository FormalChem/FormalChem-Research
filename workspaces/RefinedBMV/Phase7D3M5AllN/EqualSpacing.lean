import Newton
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace RefinedBMV.Phase7H.Newton
noncomputable section
open MeasureTheory intervalIntegral Real
set_option maxHeartbeats 1000000

def Regular (xs : List ℝ) (a d : ℝ) (k : ℕ) :=
  ∀ i ≤ k, xs[i]? = some (a + i*d)

def gap (d t : ℝ) := (exp (d*t)-1)/d

theorem gap_deriv {d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (gap d) (exp (d*t)) t := by
  apply ((((hasDerivAt_id' t).const_mul d).exp.sub_const 1).div_const d).congr_deriv
  rw [mul_one, mul_div_cancel_right₀ _ hd.ne']

private theorem gap_step (a : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) (t : ℝ) :
    J a (fun u => exp ((a+d)*u)*gap d u ^ k / k.factorial) t =
      exp (a*t)*gap d t ^ (k+1) / (k+1).factorial := by
  let f (u : ℝ) := gap d u^(k+1) / (k+1).factorial
  let g (u : ℝ) := exp (-a*u) * (exp ((a+d)*u)*gap d u^k / k.factorial)
  have he (u : ℝ) (_ : u ∈ Set.uIcc 0 t) : HasDerivAt f (g u) u := by
    apply (((gap_deriv hd u).pow (k+1)).div_const _).congr_deriv
    have h0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    unfold g
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    rw [← mul_div_assoc, ← mul_assoc, ← exp_add, show -a*u+(a+d)*u = d*u by ring]
    field_simp
  have hh : Continuous g := by unfold g gap; fun_prop
  have hi := integral_eq_sub_of_hasDerivAt he (hh.intervalIntegrable _ _)
  have h0 : f 0 = 0 := by simp [f, gap]
  rw [h0, sub_zero] at hi
  unfold J
  change exp (a*t) * (∫ u in (0:ℝ)..t, g u) = _
  rw [hi, ← mul_div_assoc]

theorem basis_regular {xs : List ℝ} {a d : ℝ} {k : ℕ} (h : Regular xs a d k)
    (hd : 0 < d) (t : ℝ) :
    basis xs k t = exp (a*t)*gap d t^k/k.factorial := by
  induction k generalizing xs a t with
  | zero =>
    have hz := h 0 le_rfl
    cases xs with
    | nil => simp at hz
    | cons r rs =>
      simp at hz
      simp [basis,hz]
  | succ k ih =>
    have hz := h 0 (Nat.zero_le _)
    cases xs with
    | nil => simp at hz
    | cons r rs =>
      simp at hz
      have hs : Regular rs (a+d) d k := by
        intro j hj
        have he := h (j+1) (by omega)
        rw [List.getElem?_cons_succ] at he
        rw [he]
        congr 1
        push_cast
        ring
      rw [basis, hz, show basis rs k = _ from funext (ih hs)]
      exact gap_step a hd k t

theorem adjacent {xs : List ℝ} {a d : ℝ} {k : ℕ} (h : Regular xs a d (k+2))
    (hd : 0 < d) (t : ℝ) :
    ((k:ℝ)+1) * basis xs (k+1) t ^ 2 =
    ((k:ℝ)+2) * basis xs k t * basis xs (k+2) t := by
  have h0 : Regular xs a d k := fun j hj => h j (by omega)
  have h1 : Regular xs a d (k+1) := fun j hj => h j (by omega)
  rw [basis_regular h0 hd, basis_regular h1 hd, basis_regular h hd,
    Nat.factorial_succ (k+1), Nat.factorial_succ k]
  have hn : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast
  simp only [pow_add]
  field_simp
  ring

theorem initial_bound {xs ys : List ℝ} {a b d e : ℝ} (hx : Regular xs a d 6)
    (hd : 0 < d) (he : 0 < e) {k : ℕ} (hk : 1 ≤ k) (hy : Regular ys b e (k+2))
    (t u : ℝ) :
    (basis xs 5 t * basis ys (k+1) u)^2 ≤
    2 * (basis xs 4 t * basis ys (k+2) u) * (basis xs 6 t * basis ys k u) := by
  have h1 := adjacent (k:=4) hx hd t
  norm_num at h1
  have h2 := adjacent hy he u
  have h3 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h4 : 0 ≤ basis xs 4 t * basis xs 6 t := by nlinarith [sq_nonneg (basis xs 5 t)]
  have h5 : 0 ≤ basis ys k u * basis ys (k+2) u := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < (k:ℝ)+2 by positivity)
    rw [← mul_assoc, ← h2]
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < (5:ℝ)*(k+1) by positivity)
  rw [mul_pow, mul_mul_mul_comm, h1, h2]
  nlinarith only [mul_nonneg (show 0 ≤ 4*(k:ℝ)-2 by linarith) (mul_nonneg h4 h5)]

end
end RefinedBMV.Phase7H.Newton
