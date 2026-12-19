import Mathlib

open Matrix Real
noncomputable section
namespace Stage8N2Sharp

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

private def turn (a b c d t : ℝ) :=
  cos t * (cos t * a + sin t * c) + sin t * (cos t * b + sin t * d)

private theorem turn_eq (a b c d : ℝ) (h : a ≤ 2/3 ∧ 2/3 ≤ d ∨ d ≤ 2/3 ∧ 2/3 ≤ a) :
    ∃ t, turn a b c d t = 2/3 := by
  have h0 : turn a b c d 0 = a := by simp [turn]
  have h1 : turn a b c d (π/2) = d := by simp [turn]
  have hc : ContinuousOn (turn a b c d) (Set.Icc 0 (π/2)) := by unfold turn; fun_prop
  have hm : (2/3:ℝ) ∈ turn a b c d '' Set.Icc 0 (π/2) := by
    rcases h with h|h
    · apply intermediate_value_Icc (by positivity) hc
      rwa [h0,h1,Set.mem_Icc]
    · apply intermediate_value_Icc' (by positivity) hc
      rwa [h0,h1,Set.mem_Icc]
  obtain ⟨t,_,ht⟩ := hm
  exact ⟨t,ht⟩

private def xy (t : ℝ) : Mat3 := !![cos t, sin t, 0; -sin t, cos t, 0; 0, 0, 1]
private def xz (t : ℝ) : Mat3 := !![cos t, 0, sin t; 0, 1, 0; -sin t, 0, cos t]
private def yz (t : ℝ) : Mat3 := !![1, 0, 0; 0, cos t, sin t; 0, -sin t, cos t]

set_option maxHeartbeats 1000000 in
private theorem rotations (t : ℝ) :
    xy t * (xy t)ᵀ = 1 ∧ xz t * (xz t)ᵀ = 1 ∧ yz t * (yz t)ᵀ = 1 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [xy,xz,yz,Matrix.mul_apply,Fin.sum_univ_three] <;>
    nlinarith [sin_sq_add_cos_sq t]

private theorem first (A : Mat3) (h : A.trace = 2) :
    ∃ Q : Mat3, Q * Qᵀ = 1 ∧ (Q * A * Qᵀ) 0 0 = 2/3 := by
  rw [trace_fin_three] at h
  by_cases h1 : A 0 0 ≤ 2/3 ∧ 2/3 ≤ A 1 1 ∨ A 1 1 ≤ 2/3 ∧ 2/3 ≤ A 0 0
  · obtain ⟨t,ht⟩ := turn_eq _ (A 0 1) (A 1 0) _ h1
    refine ⟨xy t,(rotations t).1,?_⟩
    simp [Matrix.mul_apply,Matrix.vecMul,dotProduct, Fin.sum_univ_three, xy]
    unfold turn at ht
    linarith
  · obtain ⟨t,ht⟩ := turn_eq (A 0 0) (A 0 2) (A 2 0) (A 2 2) (by grind)
    refine ⟨xz t,(rotations t).2.1,?_⟩
    simp [Matrix.mul_apply,Matrix.vecMul,dotProduct, Fin.sum_univ_three, xz]
    unfold turn at ht
    linarith

private theorem tr (A Q : Mat3) (h : Q * Qᵀ = 1) :
    (Q * A * Qᵀ).trace = A.trace := by
  rw [trace_mul_cycle, mul_eq_one_comm.mp h, one_mul]

theorem fillmore3D (A : Mat3) (_hs : A.IsSymm) (h : A.trace = 2) :
    ∃ O : Mat3, O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ ∀ i, (O * A * Oᵀ) i i = 2/3 := by
  obtain ⟨Q,hQ,h0⟩ := first A h
  let B := Q * A * Qᵀ
  change B 0 0 = _ at h0
  have hb : B.trace = 2 := (tr A Q hQ).trans h
  rw [trace_fin_three] at hb
  obtain ⟨t,ht⟩ := turn_eq (B 1 1) (B 1 2) (B 2 1) (B 2 2) (by grind)
  have hR := (rotations t).2.2
  have ho : yz t * Q * (yz t * Q)ᵀ = 1 := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (yz t) Q, hQ, Matrix.mul_one, hR]
  refine ⟨_,ho,mul_eq_one_comm.mp ho,?_⟩
  rw [transpose_mul, Matrix.mul_assoc (yz t) Q A, ← Matrix.mul_assoc,
    Matrix.mul_assoc (yz t) (Q*A)]
  change ∀ i, (yz t * B * (yz t)ᵀ) i i = 2/3
  have e0 : (yz t * B * (yz t)ᵀ) 0 0 = 2/3 := by
    simpa [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,yz] using h0
  have e1 : (yz t * B * (yz t)ᵀ) 1 1 = 2/3 := by
    simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,yz]
    unfold turn at ht
    linarith
  have e := tr B _ hR
  rw [trace_fin_three,trace_fin_three] at e
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · change (yz t * B * (yz t)ᵀ) 2 2 = _
    linarith
end Stage8N2Sharp
