module

public import Mathlib

@[expose] public section
namespace FormalChemResearch.RefinedBMV
noncomputable section

def regular (a d t : ℝ) (i : ℕ) : ℝ :=
  Real.exp (a*t) * ((Real.exp (d*t)-1)/d)^i / i.factorial

theorem regular_adjacent (a d t : ℝ) (k : ℕ) :
    (k+1 : ℝ) * regular a d t (k+1)^2 =
      (k+2 : ℝ) * regular a d t k * regular a d t (k+2) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold regular
  rw [Nat.factorial_succ (k+1),Nat.factorial_succ k]
  push_cast
  rw [pow_succ _ (k+1),pow_succ _ k]
  field_simp
  ring

theorem regular_transfer (a d t : ℝ) (k : ℕ) :
    regular a d t (k+1)^2 ≤ 2 * regular a d t k * regular a d t (k+2) := by
  apply le_of_mul_le_mul_left _ (show 0 < (k+2 : ℝ) by positivity)
  nlinarith only [regular_adjacent a d t k,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (regular a d t (k+1)))]

/-- The fourth exponent is the power of the shifted order M = n - 51. -/
def monomial (x : Fin 4 → ℝ) (e : Fin 4 → ℕ) : ℝ := ∏ i, x i ^ e i

theorem midpoint_product {l m r : Fin 4 → ℕ} (h : ∀ i, l i + r i = 2*m i)
    (x : Fin 4 → ℝ) : monomial x l * monomial x r = monomial x m ^ 2 := by
  unfold monomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_add,h,Nat.mul_comm, pow_mul]

theorem donor_transfer {l m r : Fin 4 → ℕ} (h : ∀ i, l i + r i = 2*m i)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i)
    {a b c L R Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hc : c^2 ≤ 2*a*b) (hz : Z^2 ≤ 2*L*R) :
    c*Z*monomial x m ≤ a*L*monomial x l + b*R*monomial x r := by
  have hm (e : Fin 4 → ℕ) : 0 ≤ monomial x e :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _
  have hl := hm l
  have hr := hm r
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = c^2*Z^2*(monomial x l*monomial x r) := by rw [midpoint_product h]; ring
    _ ≤ (2*a*b)*(2*L*R)*(monomial x l*monomial x r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc hz (sq_nonneg _) (by positivity)) (by positivity)
    _ ≤ _ := by nlinarith only [sq_nonneg (a*L*monomial x l - b*R*monomial x r)]

end
end FormalChemResearch.RefinedBMV
