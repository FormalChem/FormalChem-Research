import Conjectures.RefinedBMV.Phase6QmALT.CycleTrace
import Conjectures.RefinedBMV.Phase6QmALT.QmNonneg

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase6QmALT
open scoped Matrix
open Matrix
noncomputable section
variable {d m : ℕ}

private lemma expand_comm (x : Fin d → ℂ) (M N : Mat d) :
    (-(comm (diagonal x) M * comm (diagonal x) N)).trace =
      (diagonal (fun i => x i ^ 2) * M * diagonal (fun _ => 1) * N).trace +
      (diagonal (fun _ => 1) * M * diagonal (fun i => x i ^ 2) * N).trace -
        2 * (diagonal x * M * diagonal x * N).trace := by
  simp only [trace, Matrix.neg_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum, diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [comm, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

variable [NeZero m]

private def pair (x : Fin d → ℂ) (B : Mat d) (i j : Fin m) : ℂ :=
  ∑ f : Fin m → Fin d, (x (f i) - x (f j)) ^ 2 * cycleProduct B f

private lemma pair_at_zero (x : Fin d → ℂ) (B : Mat d) (k : Fin m) :
    pair x B 0 k =
      (-(comm (diagonal x) (B ^ k.val) * comm (diagonal x) (B ^ (m - k.val)))).trace := by
  by_cases hk : k = 0
  · simp [pair, hk, comm]
  have hp : 0 < k.val := Nat.pos_of_ne_zero (fun e => hk (Fin.ext e))
  rw [expand_comm, ← marked_cycle B _ _ k hp, ← marked_cycle B _ _ k hp,
    ← marked_cycle B _ _ k hp, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

private lemma pair_shift (x : Fin d → ℂ) (B : Mat d) (i k : Fin m) :
    pair x B i (i + k) = pair x B 0 k := by
  let e := Equiv.addLeft i
  let τ := e.symm.arrowCongr (Equiv.refl (Fin d))
  refine Fintype.sum_equiv τ _ _ fun f => ?_
  have he (j : Fin m) : τ f j = f (i + j) := rfl
  have h : cycleProduct B (τ f) = cycleProduct B f := by
    refine Fintype.prod_equiv e _ _ fun j => ?_
    rw [he, he, ← add_assoc]
    rfl
  rw [h, he, he, add_zero]

omit [NeZero m] in
private lemma unordered_pairs (g : Fin m → ℂ) :
    2 * (∑ i, ∑ j with i < j, (g i - g j) ^ 2) =
      ∑ i, ∑ j, (g i - g j) ^ 2 := by
  simp_rw [Finset.sum_filter]
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, not_lt.mpr hij.le]
  · simp [hij]
  · simp [hij, not_lt.mpr hij.le, sub_sq_comm (g j) (g i)]

private lemma sum_pairs (x : Fin d → ℂ) (B : Mat d) :
    ∑ i : Fin m, ∑ j : Fin m, pair x B i j = (m : ℂ) * ∑ k : Fin m, pair x B 0 k := by
  have h (i : Fin m) : ∑ j : Fin m, pair x B i j = ∑ k : Fin m, pair x B 0 k := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (pair x B i)]
    exact Finset.sum_congr rfl fun k _ => pair_shift x B i k
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

def cycleSum (m : ℕ) [NeZero m] (δ : Fin d → ℝ) (B : Mat d) : ℂ :=
  ∑ f : Fin m → Fin d,
    ((∑ i, ∑ j with i < j, (δ (f i) - δ (f j)) ^ 2 : ℝ) : ℂ) * cycleProduct B f

def QmCycles (m : ℕ) [NeZero m] (δ : Fin d → ℝ) (B : Mat d) : ℝ :=
  (cycleSum m δ B).re

private lemma cycles_to_pairs (δ : Fin d → ℝ) (B : Mat d) :
    2 * cycleSum m δ B =
      (m : ℂ) * ∑ k : Fin m, pair (fun a => (δ a : ℂ)) B 0 k := by
  rw [← sum_pairs]
  unfold pair
  have hs (g : Fin m → Fin m → (Fin m → Fin d) → ℂ) :
      ∑ i, ∑ j, ∑ f, g i j f = ∑ f, ∑ i, ∑ j, g i j f := by
    simp_rw [Finset.sum_comm (γ := Fin m) (α := Fin m → Fin d)]
  rw [hs, cycleSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  push_cast
  rw [← mul_assoc, unordered_pairs (fun i => (δ (f i) : ℂ))]
  simp_rw [Finset.sum_mul]

theorem cycleSum_eq_trace (δ : Fin d → ℝ) (B : Mat d) :
    2 * cycleSum m δ B = (m : ℂ) * ∑ k ∈ Finset.Ico 1 m,
      (-(comm (diagonal (fun a => (δ a : ℂ))) (B ^ k) *
        comm (diagonal (fun a => (δ a : ℂ))) (B ^ (m - k)))).trace := by
  let D : Mat d := diagonal (fun a => (δ a : ℂ))
  let t := fun k : ℕ => (-(comm D (B ^ k) * comm D (B ^ (m - k)))).trace
  rw [cycles_to_pairs]
  simp_rw [pair_at_zero]
  rw [Fin.sum_univ_eq_sum_range t, Finset.sum_Ico_eq_sub t (NeZero.pos m),
    Finset.sum_range_one, show t 0 = 0 by simp [t, comm], sub_zero]

theorem Qm_eq_cycles_diagonal (δ : Fin d → ℝ) (B : Mat d) :
    Q_m m (diagonal (fun a => (δ a : ℂ))) B = QmCycles m δ B := by
  have h := congrArg Complex.re (cycleSum_eq_trace (m := m) δ B)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, show (2 : ℂ).re = 2 by simp,
    show (2 : ℂ).im = 0 by simp, zero_mul, sub_zero, Complex.re_sum] at h
  unfold Q_m QmCycles
  linarith

omit [NeZero m] in
private lemma comm_trace_real {D B : Mat d} (hD : D.IsHermitian) (hB : B.IsHermitian)
    (k l : ℕ) :
    star (-(comm D (B ^ k) * comm D (B ^ l))).trace =
      (-(comm D (B ^ k) * comm D (B ^ l))).trace := by
  have h (i : ℕ) : (comm D (B ^ i))ᴴ = -comm D (B ^ i) := by
    rw [comm, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_pow,
      hD.eq, hB.eq, neg_sub]
  rw [← trace_conjTranspose, conjTranspose_neg, conjTranspose_mul, h, h, neg_mul_neg,
    trace_neg, trace_mul_comm, ← trace_neg]

theorem cycleSum_real (δ : Fin d → ℝ) {B : Mat d} (hB : B.IsHermitian) :
    (QmCycles m δ B : ℂ) = cycleSum m δ B := by
  have hd : (diagonal (fun a => (δ a : ℂ))).IsHermitian := by
    unfold IsHermitian
    rw [diagonal_conjTranspose]
    congr 1
  have hs : star (cycleSum m δ B) = cycleSum m δ B := by
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 from two_ne_zero)
    rw [show 2 * star (cycleSum m δ B) = star (2 * cycleSum m δ B) by simp,
      cycleSum_eq_trace, star_mul, star_natCast, star_sum, mul_comm]
    exact congrArg ((m : ℂ) * ·) (Finset.sum_congr rfl fun k _ => comm_trace_real hd hB k (m - k))
  have hi := congrArg Complex.im hs
  simp only [RCLike.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]; linarith

theorem Qm_eq_cycles {D B : Mat d} (U : Uni d) (δ : Fin d → ℝ)
    (hd : D = spectralSum U (fun a => (δ a : ℂ))) :
    Q_m m D B = QmCycles m δ (inBasis U B) := by
  rw [Qm_inBasis m U, hd, inBasis_spectralSum, Qm_eq_cycles_diagonal]

theorem Qm_eq_cycleSum {D B : Mat d} (U : Uni d) (δ : Fin d → ℝ)
    (hd : D = spectralSum U (fun a => (δ a : ℂ))) (hb : B.IsHermitian) :
    (Q_m m D B : ℂ) = cycleSum m δ (inBasis U B) := by
  rw [Qm_eq_cycles U δ hd, cycleSum_real δ (inBasis_hermitian U hb)]

end
end RefinedBMV.Phase6QmALT
