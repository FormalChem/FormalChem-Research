import Stage8Universal.D512.Analytic.ProfileRatio

noncomputable section
namespace Stage8Universal.D512.Candidate
open Finset Stage8Universal.Bernstein
set_option maxHeartbeats 1200000

def polyOf (n : ℕ) (f : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ range (n+1), Polynomial.monomial i (weight n i * f i)

theorem poly_eval (n : ℕ) (f : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    (polyOf n f).eval x = (1+x)^n * value (x/(1+x)) f n 0 := by
  rw [polyOf,Polynomial.eval_finsetSum,expand,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Polynomial.eval_monomial,Nat.zero_add,φ,
    show 1 - x/(1+x) = 1/(1+x) by field_simp; ring,div_pow,div_pow,
    show (1+x)^n = (1+x)^(n-i)*(1+x)^i by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp
  simp

theorem uniqueness {n : ℕ} {f g : ℕ → ℝ} (h : ∀ x, value x f n 0 = value x g n 0)
    {i : ℕ} (hi : i ≤ n) : f i = g i := by
  have he : polyOf n f = polyOf n g := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro x hx
    exact (poly_eval _ _ hx).trans ((congrArg ((1+x)^n * ·) (h _)).trans (poly_eval _ _ hx).symm)
  have coeff (a : ℕ → ℝ) : (polyOf n a).coeff i = weight n i * a i := by
    rw [polyOf,Polynomial.finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · simp
    · intro j _ hj
      simp [Polynomial.coeff_monomial,Ne.symm hj]
  exact mul_left_cancel₀ (pos_weight hi).ne' (by rw [← coeff,← coeff,he])

theorem blend_unique {m n : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ x y, blend m n f x y = blend m n g x y) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    f i j = g i j := by
  apply uniqueness _ hj
  intro y
  exact uniqueness (f := fun i => value y (f i) n 0) (g := fun i => value y (g i) n 0)
    (fun x => h x y) hi

def promoted (n d : ℕ) (f : ℕ → ℝ) (i : ℕ) := (weight n d)⁻¹ * liftRow n d f i

theorem promoted_val {n d : ℕ} (hd : d ≤ n) (f : ℕ → ℝ) (x : ℝ) :
    value x (promoted n d f) n 0 = value x f d 0 := by
  unfold promoted
  rw [value_mul,lift_value n d f x hd,weight,inv_mul_cancel_left₀ (by exact_mod_cast (Nat.choose_pos hd).ne')]

theorem promoted_mono {n d i : ℕ} (hd : d ≤ n) (hi : i ≤ n)
    {f g : ℕ → ℝ} {e : ℝ} (h : ∀ k ≤ d, f k ≤ g k + e) :
    promoted n d f i ≤ promoted n d g i + e := by
  have he : promoted n d (fun k => g k + e) i = promoted n d g i + e := by
    apply uniqueness (g := fun i => promoted n d g i + e) _ hi
    intro x
    rw [promoted_val hd,value_add,value_add,promoted_val hd,average_const,average_const]
  rw [← he]
  unfold promoted liftRow
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (inv_nonneg.mpr (pos_weight hd).le)
  exact mul_le_mul_of_nonneg_left (h k (by have := mem_range.mp hk;omega)) (by positivity)

end Stage8Universal.D512.Candidate
