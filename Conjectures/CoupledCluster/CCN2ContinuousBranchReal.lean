import Conjectures.CoupledCluster.CCN2ContinuousBranchNorm
import Conjectures.CoupledCluster.CCN2ContinuousBranchAlgebra

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Matrix

noncomputable section

def parameters (I : N2ActiveIntegralsR) (a : Idx) := (D:ℝ) * n2ParamVec I a
def pquad (I : N2ActiveIntegralsR) (r : Key) := parameters I (idx r)

theorem param_idx (I : N2ActiveIntegralsR) (r : Key) :
    n2ParamVec I (idx r) = n2QuadERIVal I r := by
  rw [n2QuadERIVal_eq_n2ERIVal]
  exact Fin.append_right ..

theorem extend_real (y : Key → ℤ) (I : N2ActiveIntegralsR) :
    ∑ a, (embed y a:ℝ) * n2ParamVec I a = ∑ r, (y r:ℝ) * n2QuadERIVal I r := by
  simp only [embed, Int.cast_sum, Int.cast_ite, Int.cast_zero, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [param_idx]

theorem combine_proj {κ : Type} {n} (P : ZMat 51 51) (A : Fin n → Idx → κ → ℤ)
    (x : Fin n → ℝ) (i : Idx) (k : κ) :
    combination (project P A) x i k = ∑ j, (P i j:ℝ) * combination A x j k := by
  simp only [combination, project, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

namespace Cert
variable (d : Cert) (I : N2ActiveIntegralsR)

def center : E 51 := WithLp.toLp 2 fun j => (d.c j:ℝ) / 1000000000
def pre : RMat 51 51 := fun i j => (d.P i j:ℝ) / S
def jacobian := n2LinMat I + n2QuadJac I d.center

private theorem j_eval (i k : Idx) :
    ∑ a, (d.J a i k:ℝ) * n2ParamVec I a = (C:ℝ) * d.jacobian I i k := by
  simp only [J, Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib, extend_real,
    jacobian, Matrix.add_apply, n2LinMat_eq_param_sum, n2QuadJac_eq_quad_sum, mul_add,
    Finset.mul_sum, Int.cast_sum, Finset.sum_mul, center]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      norm_num [C]; ring

theorem j_real (i k : Idx) :
    combination (project d.P d.J) (parameters I) i k =
      (Jscale:ℝ) * (d.pre * d.jacobian I) i k := by
  have aux (l : Idx) : combination d.J (parameters I) l k =
      (D:ℝ) * ((C:ℝ)*d.jacobian I l k) := by
    rw [← d.j_eval I]
    simp only [combination, parameters, Finset.mul_sum, mul_left_comm]
  rw [combine_proj, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [aux]; norm_num [Jscale,pre,S]; ring

theorem q_real (i j k : Idx) :
    combination (project d.P Q) (pquad I) i (j,k) =
      (Qscale:ℝ) * ∑ l, d.pre i l * n2QuadCoeff I l j k := by
  rw [combine_proj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [combination, Q, pquad, parameters, param_idx, n2QuadCoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by norm_num [Qscale,pre,S]; ring

private theorem quad_center (i : Idx) :
    n2QuadMap I d.center i =
      (2:ℝ)⁻¹ * ∑ k, n2QuadJac I d.center i k * d.center k := by
  simp only [n2QuadMap, n2QuadBilin, WithLp.ofLp_toLp, n2QuadJac, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem f_eval (i : Idx) :
    ∑ a, (d.F a i:ℝ) * n2ParamVec I a =
      2 * (C:ℝ)^2 * n2RealPoly I d.center i := by
  have hb : ∑ a, ((2:ℝ)*C^2*(embed (fun r => n2ConstBasis r i) a:ℝ)) * n2ParamVec I a =
      2*(C:ℝ)^2*n2ConstVec I i := by
    simp only [mul_assoc, ← Finset.mul_sum, extend_real, n2ConstVec, WithLp.ofLp_toLp]
    simp only [mul_comm]
  have hj (k : Idx) :
      ∑ a, ((C:ℝ)*n2LinBasis a i k + d.J a i k) * n2ParamVec I a =
      (C:ℝ)*n2LinMat I i k + C*d.jacobian I i k := by
    simp only [add_mul, Finset.sum_add_distrib, d.j_eval]
    rw [n2LinMat_eq_param_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ rfl; exact Finset.sum_congr rfl fun _ _ => by ring
  have hm : matCLM (n2LinMat I) d.center i = ∑ k, n2LinMat I i k * d.center k := rfl
  simp only [F, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_sum]
  conv_lhs =>
    arg 2; ext a; rw [add_mul]
  rw [Finset.sum_add_distrib]
  rw [hb, n2RealPoly, PiLp.add_apply, PiLp.add_apply, hm, quad_center]
  rw [mul_add, mul_add, add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_right_comm _ (d.c k:ℝ) _, ← Finset.sum_mul, hj]
  norm_num [jacobian, center, C]
  ring

theorem f_real (h : d.Algebra) (i : Idx) :
    ∑ a, (d.B i a:ℝ) * parameters I a =
      (Fscale:ℝ) * matCLM d.pre (n2RealPoly I d.center) i := by
  rw [h.B_eq i]
  have hm : matCLM d.pre (n2RealPoly I d.center) i =
      ∑ j, d.pre i j * n2RealPoly I d.center j := rfl
  simp only [projF, Int.cast_sum, Int.cast_mul, Finset.sum_mul, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = (d.P i j:ℝ)*D * ∑ a, (d.F a j:ℝ) * n2ParamVec I a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold parameters; ring
    _ = _ := by rw [d.f_eval I]; norm_num [Fscale,pre,S]; ring

end Cert
end

end W4_CoupledCluster.CCN2ContinuousBranch
