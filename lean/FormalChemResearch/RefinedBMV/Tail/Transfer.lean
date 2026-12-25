module

public import FormalChemResearch.RefinedBMV.Tail.Newton

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Newton
open Real intervalIntegral
noncomputable section

theorem J_add (r t : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    J r (fun x => f x + g x) t = J r f t + J r g t := by
  unfold J
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add, mul_add] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem J_scalar (r t a : ℝ) (f : ℝ → ℝ) :
    J r (fun x => a * f x) t = a * J r f t := by
  unfold J
  simp_rw [mul_left_comm (exp (-r*_)) a,intervalIntegral.integral_const_mul]
  ring

theorem J_transfer {f g h : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hp : ∀ u, 0 ≤ u → 0 ≤ f u ∧ 0 ≤ h u ∧ g u ^ 2 ≤ c * f u * h u)
    (r t : ℝ) (ht : 0 ≤ t) : J r g t ^ 2 ≤ c * J r f t * J r h t := by
  have p (x : ℝ) : 0 ≤ J r f t * (x*x) + 2 * J r g t * x + c * J r h t := by
    have e : 0 ≤ J r (fun u => (x*x) * f u + (2*x) * g u + c * h u) t := by
      refine J_nonneg r ht fun u hu => ?_
      obtain ⟨h₁,h₂,h₃⟩ := hp u hu
      have hsq := mul_le_mul_of_nonneg_left h₃ (sq_nonneg x)
      have h₄ : -(2*x*g u) ≤ (x*x)*f u + c*h u := by
        apply le_of_sq_le_sq _ (by nlinarith [mul_nonneg (sq_nonneg x) h₁,mul_nonneg hc h₂])
        nlinarith only [hsq,sq_nonneg (x^2*f u - c*h u)]
      linarith
    rw [J_add _ _ (by fun_prop) (by fun_prop),J_add _ _ (by fun_prop) (by fun_prop),
      J_scalar,J_scalar,J_scalar] at e
    linarith
  have e := discrim_le_zero p
  unfold discrim at e
  linarith

def Adjacent (xs : List ℝ) (k : ℕ) (c : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → basis xs (k+1) t ^ 2 ≤ c * basis xs k t * basis xs (k+2) t

theorem Adjacent.prefix {xs : List ℝ} {k : ℕ} {c : ℝ} (h : Adjacent xs k c)
    (hc : 0 ≤ c) (ys : List ℝ) : Adjacent (ys ++ xs) (ys.length+k) c := by
  induction ys with
  | nil => simpa using h
  | cons r ys ih =>
    intro t ht
    rw [List.cons_append,List.length_cons,Nat.succ_add]
    exact J_transfer hc (continuous_basis (ys ++ xs) (ys.length+k)) (continuous_basis _ _) (continuous_basis _ _)
      (fun u hu => ⟨basis_nonneg _ _ hu,basis_nonneg _ _ hu,ih u hu⟩) r t ht

theorem regular_prefix (a d t : ℝ) (hd : 0 < d) (k n : ℕ) (hk : k < n) (xs : List ℝ) :
    basis (progression a d n ++ xs) k t = regular a d t k := by
  have aux (p q : ℕ) (h : p ≤ q) (z : ℝ) :
      ∃ ys, progression z d q ++ xs = progression z d p ++ ys := by
    induction p generalizing z q with
    | zero => exact ⟨_,rfl⟩
    | succ p ih =>
      cases q with
      | zero => omega
      | succ q =>
        obtain ⟨ys,e⟩ := ih q (by omega) (z+d)
        exact ⟨ys,by rw [progression,progression,List.cons_append,List.cons_append,e]⟩
  obtain ⟨ys,e⟩ := aux (k+1) n hk a
  rw [e,regular_basis a d t hd]

theorem regular_bound (a d : ℝ) (hd : 0 < d) (k n : ℕ) (hk : k+2 < n)
    (xs : List ℝ) {c : ℝ} (hc : (k:ℝ)+2 ≤ c*(k+1)) :
    Adjacent (progression a d n ++ xs) k c := by
  intro t ht
  have hp := mul_nonneg (basis_nonneg (progression a d n ++ xs) k ht)
    (basis_nonneg (progression a d n ++ xs) (k+2) ht)
  rw [regular_prefix a d t hd _ _ (by omega) xs,regular_prefix a d t hd _ _ hk xs] at hp
  rw [regular_prefix a d t hd _ _ (by omega) xs,regular_prefix a d t hd _ _ (by omega) xs,
    regular_prefix a d t hd _ _ hk xs]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
  rw [regular_adjacent]
  nlinarith only [mul_le_mul_of_nonneg_right hc hp]

theorem diagonal_transfer {xs ys : List ℝ} {i j : ℕ}
    (hx : Adjacent xs i (6/5)) (hy : Adjacent ys j (6/5))
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (basis xs (i+1) t * basis ys (j+1) u)^2 ≤
      2 * (basis xs i t * basis ys j u) * (basis xs (i+2) t * basis ys (j+2) u) := by
  rw [mul_pow]
  have p := hx t ht
  have q := hy u hu
  have e := mul_le_mul p q (sq_nonneg _) ((sq_nonneg _).trans p)
  have h := mul_nonneg (mul_nonneg (basis_nonneg xs i ht) (basis_nonneg ys j hu))
    (mul_nonneg (basis_nonneg xs (i+2) ht) (basis_nonneg ys (j+2) hu))
  nlinarith only [e,h]

end
end FormalChemResearch.RefinedBMV.Newton
