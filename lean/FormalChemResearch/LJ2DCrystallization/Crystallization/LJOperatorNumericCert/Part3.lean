module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJOperatorNumericCert.Part2

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

open LJMod36Spectral LJMod36AtomicCert LJKernelIV LJEwaldConstants
open LJA2ThetaPoisson hiding bGeom bGeom_pos theta
open scoped Matrix

namespace LJOperatorNumericCert
noncomputable section

open LJBochnerKernel
open LJMod36Operators hiding R0 residue residue_mem cScale cScale_pos vs scaledExpInt shift

theorem y2_eq (i : Fin 20) :
    -finiteTarget (target CposVal CnegVal (-6) (-3) HDamp) i.succ = y2_fin i := by
  unfold y2_fin
  congr 1
  apply target_finite
  · unfold target signedMoment xNode
    have ha := neg_moment 6 HDamp (finiteNodes (slot i))
    have hb := neg_moment 3 HDamp (finiteNodes (slot i))
    norm_num only [Nat.cast_ofNat] at ha hb ⊢
    rw [ha, hb]
    ring
  · unfold target signedMoment xNode
    have ha := neg_moment 5 HDamp (finiteNodes (slot i))
    have hb := neg_moment 2 HDamp (finiteNodes (slot i))
    norm_num only [Nat.cast_ofNat] at ha hb ⊢
    rw [ha, hb]
    ring

theorem p_sol_eq : p_sol - R20 *ᵥ p_sol = plus_rhs := by
  have h : (1-R20) *ᵥ p_sol = plus_rhs := by
    rw [p_sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp one_sub_R20_isUnit), Matrix.one_mulVec]
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using h

theorem m_sol_eq : m_sol + R20 *ᵥ m_sol = minus_rhs := by
  have h : (1+R20) *ᵥ m_sol = minus_rhs := by
    rw [m_sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp one_add_R20_isUnit), Matrix.one_mulVec]
  simpa only [Matrix.add_mulVec, Matrix.one_mulVec] using h

theorem solve_equations (i : Fin 20) :
    a1_fin i.succ = R_op a2_fin i.succ + r1 CposVal CnegVal i.succ ∧
    a2_fin i.succ = R_op a1_fin i.succ + r2 CposVal CnegVal i.succ := by
  have hp := congrFun p_sol_eq i
  have hm := congrFun m_sol_eq i
  have hy := y2_eq i
  simp only [Pi.sub_apply,Pi.add_apply,plus_rhs,minus_rhs] at hp hm
  have ha : (fun j : Fin 20 => a1_fin j.succ) = (2:ℝ)⁻¹ • (p_sol+m_sol) := by
    funext j
    simp [a1_fin,div_eq_inv_mul]
  have hb : (fun j : Fin 20 => a2_fin j.succ) = (2:ℝ)⁻¹ • (p_sol-m_sol) := by
    funext j
    simp [a2_fin,div_eq_inv_mul]
  have hr1 : r1 CposVal CnegVal i.succ =
      LJMod36Operators.R0 C_abs i.succ + y1_fin i := by
    rw [← y1_eq]
    simp [r1,origin]
  have hr2 : r2 CposVal CnegVal i.succ =
      LJMod36Operators.R0 (-C_abs) i.succ + y2_fin i := by
    rw [← hy]
    simp [r2,origin,sub_eq_add_neg]
  rw [R_op_row, R_op_row, ha,hb,hr1,hr2,R0_row,R0_row]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply, Pi.sub_apply, a1_fin, a2_fin, WithLp.ofLp_toLp, Fin.cons_succ]
  constructor <;> linarith only [hp,hm]

theorem finite_equation_one : a1_fin = R_op a2_fin + r1 CposVal CnegVal := by
  ext j
  cases j using Fin.cases with
  | zero =>
    simp [a1_fin, r1, R_op_zero, LJMod36Operators.R0, finiteMap_zero, finiteTarget,origin]
  | succ i => exact (solve_equations i).1

theorem finite_equation_two : a2_fin = R_op a1_fin + r2 CposVal CnegVal := by
  ext j
  cases j using Fin.cases with
  | zero =>
    simp [a2_fin, r2, R_op_zero, LJMod36Operators.R0, finiteMap_zero, finiteTarget,origin]
  | succ i => exact (solve_equations i).2

lemma l1_comp {A B : Mat21} (h : A * B = 1) :
    (l1Op A).comp (l1Op B) = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  change WithLp.toLp 1 (A *ᵥ (B *ᵥ WithLp.ofLp u)) = u
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma op_minus : 1-R_op = l1Op (1-R21) := by
  rw [R_op_eq]
  apply ContinuousLinearMap.ext
  intro u
  change u - WithLp.toLp 1 (R21 *ᵥ WithLp.ofLp u) =
    WithLp.toLp 1 ((1-R21) *ᵥ WithLp.ofLp u)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl
lemma op_plus : 1+R_op = l1Op (1+R21) := by
  rw [R_op_eq]
  apply ContinuousLinearMap.ext
  intro u
  change u + WithLp.toLp 1 (R21 *ᵥ WithLp.ofLp u) =
    WithLp.toLp 1 ((1+R21) *ᵥ WithLp.ofLp u)
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  rfl

def operatorCertHypotheses : OperatorCertHypotheses CposVal CnegVal where
  Lplus := l1Op (1-R21)⁻¹
  Lminus := l1Op (1+R21)⁻¹
  plus_right := by
    rw [op_minus]
    exact l1_comp (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp one_sub_R21_isUnit))
  plus_left := by
    rw [op_minus]
    exact l1_comp (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp one_sub_R21_isUnit))
  minus_right := by
    rw [op_plus]
    exact l1_comp (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp one_add_R21_isUnit))
  minus_left := by
    rw [op_plus]
    exact l1_comp (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp one_add_R21_isUnit))
  plus_bound := by rw [← matNorm_eq_opNorm]; exact inv_one_sub_R21_norm
  minus_bound := by rw [← matNorm_eq_opNorm]; exact inv_one_add_R21_norm
  a1_fin := a1_fin
  a2_fin := a2_fin
  eq1 := finite_equation_one
  eq2 := finite_equation_two
  finite_norm := sum_norm_a12_le
  finite_max := max_norm_a12_add_delta_le
  B_bound := B_cap_le
  C_bound := (le_max_left _ _).trans normC_disc_le
  D_bound := D_cap_le
  A_bound := normA_disc_le
  K_bound := normKTV_disc_le
  Y_bound := Y_cap_le
  finite_curvature := fun s hs => (L_le_disc s).trans (L_disc_le s hs)
  tail_curvature := T_disc_le
  first_barrier := Vhat_disc_first
  last_barrier := Vhat_disc_last
  first_target := VW_curv_majorant_first
  last_target := VW_curv_majorant_last

theorem operator_certificate : Nonempty (OperatorCertHypotheses CposVal CnegVal) :=
  ⟨operatorCertHypotheses⟩

end
end LJOperatorNumericCert
