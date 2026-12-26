module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

open scoped RealInnerProductSpace
abbrev Direction := EuclideanSpace ℝ (Fin 3)

noncomputable def quadrupole (x : Direction) (a b : Fin 3) : ℝ :=
  x a * x b - if a = b then 1/3 else 0

theorem li5_quadrupole_kernel (x y : Direction) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (3/2 : ℝ) * (∑ a, ∑ b, quadrupole x a b * quadrupole y a b) =
      (3 * ⟪x,y⟫^2 - 1)/2 := by
  have xx := real_inner_self_eq_norm_sq x
  have yy := real_inner_self_eq_norm_sq y
  rw [PiLp.inner_apply] at xx yy
  simp [PiLp.inner_apply, Fin.sum_univ_succ, quadrupole, hx, hy] at xx yy ⊢
  linarith only [xx, yy]

private theorem gram_expand {N D : Type*} [Fintype N] [Fintype D]
    (f : N → D → ℝ) (w : N → ℝ) :
    (∑ a, (∑ i, w i * f i a)^2) = ∑ i, ∑ j, w i * w j * (∑ a, f i a*f j a) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

theorem li5_quadrupole_identity {k : ℕ} (x : Fin 5 → Direction) (hx : ∀ i, ‖x i‖ = 1)
    (v : Fin k → Fin 5 → ℝ) :
    (3/2 : ℝ) * (∑ q, ∑ a : Fin 3 × Fin 3, (∑ i, v q i * quadrupole (x i) a.1 a.2)^2) =
      ∑ q, ∑ i, ∑ j, v q i * v q j * ((3 * ⟪x i,x j⟫^2 - 1)/2) := by
  simp_rw [gram_expand (fun i (a : Fin 3 × Fin 3) => quadrupole (x i) a.1 a.2)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← li5_quadrupole_kernel _ _ (hx i) (hx j), Fintype.sum_prod_type]
  ring

theorem li5_quadrupole_psd {k : ℕ} (x : Fin 5 → Direction) (hx : ∀ i, ‖x i‖ = 1)
    (v : Fin k → Fin 5 → ℝ) :
    0 ≤ ∑ q, ∑ i, ∑ j, v q i * v q j * ((3 * ⟪x i,x j⟫^2 - 1)/2) := by
  rw [← li5_quadrupole_identity x hx v]
  positivity

theorem li5_frame_bound (x : Fin 5 → Direction) (hx : ∀ i, ‖x i‖ = 1) :
    (25/3 : ℝ) ≤ ∑ i, ∑ j, ⟪x i,x j⟫^2 := by
  have h := li5_quadrupole_psd x hx (k := 1) (fun _ _ => 1)
  simp only [one_mul, div_eq_mul_inv, sub_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  norm_num [nsmul_eq_mul] at h
  linarith

theorem li5_no_five_orthogonal (x : Fin 5 → Direction) (hx : ∀ i, ‖x i‖ = 1) :
    ¬ Pairwise (fun i j => ⟪x i,x j⟫ = 0) := by
  intro h
  have entry (i j : Fin 5) : ⟪x i,x j⟫^2 = if i=j then 1 else 0 := by
    by_cases hij : i=j
    · subst j; simp [hx]
    · simp [h hij, hij]
  have hf := li5_frame_bound x hx
  simp_rw [entry] at hf
  norm_num at hf

theorem li5_dipole_identity {k : ℕ} (x : Fin 5 → Direction) (u : Fin k → Fin 5 → ℝ) :
    (∑ p, ‖∑ i, u p i • x i‖^2) = ∑ p, ∑ i, ∑ j, u p i * u p j * ⟪x i,x j⟫ := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem li5_dipole_psd {k : ℕ} (x : Fin 5 → Direction) (u : Fin k → Fin 5 → ℝ) :
    0 ≤ ∑ p, ∑ i, ∑ j, u p i * u p j * ⟪x i,x j⟫ := by
  rw [← li5_dipole_identity]
  positivity

/-- Supporting plane of (r²+s²+β)/D, followed by the tangent to the
    distance at d. The resulting quadratic is concave in the radius offsets. -/
theorem li5_pair_convex_bound (r s a b beta D d t : ℝ)
    (hD : 0 < D) (hd : 0 < d) (hb : 0 ≤ beta)
    (hDist : D^2 = r^2+s^2-2*r*s*t) :
    (a^2+b^2+beta)/d + 2*(a*(r-a)+b*(s-b))/d -
      (a^2+b^2+beta)*(r^2+s^2-2*r*s*t-d^2)/(2*d^3) ≤
      (r^2+s^2+beta)/D := by
  rw [← hDist]
  have h := add_nonneg (sq_nonneg (d*r-D*a)) (sq_nonneg (d*s-D*b))
  have hβ := mul_nonneg hb (sq_nonneg (D-d))
  have hdist := mul_nonneg (show 0 ≤ D*(a^2+b^2+beta) by positivity) (sq_nonneg (D-d))
  field_simp
  nlinarith only [mul_nonneg hd.le h, mul_nonneg hd.le hβ, hdist]

end AtomicIonization.LithiumDianion
