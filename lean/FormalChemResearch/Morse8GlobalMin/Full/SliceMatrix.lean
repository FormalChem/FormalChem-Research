module

public import FormalChemResearch.Morse8GlobalMin.Full.Forms
public import FormalChemResearch.Morse8GlobalMin.Full.Gauge

@[expose] public section


/-! Ambient stiffness matrix and the six rigid-motion constraints. Adding
their Gram matrix does not change the quadratic form on the rigid slice. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
open scoped Matrix
set_option maxHeartbeats 1500000

abbrev AxisIndex := Fin 8 × Fin 3

noncomputable def spring (s : ℚ) (i j : Fin 8) (a b : Fin 3) : ℝ :=
  let v := (lines (orbitOf i j)).atStep s
  let Y := criticalPoint
  if i = j then 0 else (if a = b then (v.1:ℝ) else 0) +
    (v.2:ℝ)*(Y i a-Y j a)*(Y i b-Y j b)

noncomputable def stiffness (s : ℚ) (u v : AxisIndex) :=
  (if u.1 = v.1 then ∑ j, spring s u.1 j u.2 v.2 else 0) - spring s u.1 v.1 u.2 v.2

noncomputable def penalty (u v : AxisIndex) : ℝ :=
  let Y := criticalPoint
  (if u.2 = v.2 then 1 + ∑ a, Y u.1 a*Y v.1 a else 0) - Y u.1 v.2*Y v.1 u.2

noncomputable def evaluate (M : AxisIndex → AxisIndex → ℝ) (D : Points 3 8) :=
  ∑ u, D u.1 u.2 * ∑ v, M u v * D v.1 v.2

noncomputable def energyForm (s : ℚ) (D : Points 3 8) :=
  ∑ p ∈ unorderedPairs 8, let v := (lines (orbitOf p.1 p.2)).atStep s
    (v.1:ℝ)*sqDist D p.1 p.2 + v.2*(edgeDot criticalPoint D p.1 p.2)^2

theorem penalty_zero (D : Points 3 8) (h : rigidSlice criticalPoint D) : evaluate penalty D = 0 := by
  have H (a b : Fin 3) : (∑ j, criticalPoint j b*D j a) = ∑ j, criticalPoint j a*D j b := by
    have hv := congrArg (fun m : Matrix (Fin 3) (Fin 3) ℝ => m b a) h.2
    simpa only [Matrix.transpose_apply,Matrix.mul_apply,mul_comm] using hv
  apply Finset.sum_eq_zero
  rintro ⟨i,a⟩ _
  suffices (∑ v : AxisIndex, penalty (i,a) v*D v.1 v.2) = 0 by rw [this,mul_zero]
  rw [Fintype.sum_prod_type]
  simp only [penalty,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,add_mul,one_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun j b => criticalPoint i b * criticalPoint j a * D j b)]
  apply sub_eq_zero.mpr
  rw [h.1 a,zero_add]
  exact Finset.sum_congr rfl fun b _ => by simp only [mul_assoc,← Finset.mul_sum]; rw [H]

private theorem spring_swap (s : ℚ) (i j : Fin 8) (a b : Fin 3) :
    spring s j i a b = spring s i j a b := by
  have h : ∀ i j, orbitOf j i = orbitOf i j := by decide +kernel
  simp only [spring,h i j,eq_comm (a := j) (b := i)]
  split <;> ring

private theorem pair_eval (s : ℚ) (D : Points 3 8) (i j : Fin 8) (h : i ≠ j) :
    (∑ a, ∑ b, spring s i j a b*(D i a-D j a)*(D i b-D j b)) =
      let v := (lines (orbitOf i j)).atStep s
      (v.1:ℝ)*sqDist D i j + v.2*(edgeDot criticalPoint D i j)^2 := by
  simp only [spring,ite_eq_right h,sqDist,edgeDot,Fin.sum_univ_succ]
  simp
  ring

theorem stiffness_eq (s : ℚ) (D : Points 3 8) : evaluate (stiffness s) D = energyForm s D := by
  let f := fun i j => ∑ a, ∑ b, D i a*(spring s i j a b*(D i b-D j b))
  have left : evaluate (stiffness s) D = ∑ i, ∑ j, f i j := by
    simp only [evaluate,Fintype.sum_prod_type,stiffness,sub_mul,ite_mul,zero_mul,
      Finset.sum_sub_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [Finset.sum_comm (f := fun j a => ∑ b, D i a*(spring s i j a b*(D i b-D j b)))]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm (f := fun j b => if i = j then ∑ k, spring s i k a b * D j b else 0)]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.sum_comm (f := fun j b => spring s i j a b * D j b)]
    simp only [mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
    rw [Finset.sum_comm,Finset.sum_comm (f := fun b j => D i a*(spring s i j a b*D j b))]
  have right : energyForm s D = ∑ p ∈ unorderedPairs 8, (f p.1 p.2 + f p.2 p.1) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← pair_eval s D p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)]
    unfold f
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [spring_swap s p.1 p.2]
    ring
  have h (i j : Fin 8) : f i j = (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt_of_gt h]
    · simp [f,h]
    · simp [h,not_lt_of_gt h]
  rw [left,right,unorderedPairs,Finset.sum_filter,Fintype.sum_prod_type]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [h]
  simp only [ite_add_zero,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then f i j else 0)]

end Morse8
