import Conjectures.CoupledCluster.CCN2ContinuousBranchReal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Matrix
noncomputable section

private theorem scaled_le {x b a : ℝ} (ha : 0 < a) (_hb : 0 ≤ b)
    (h : a^2 * x ≤ (a*b)^2) : x ≤ b^2 := by
  rw [mul_pow] at h
  exact le_of_mul_le_mul_left h (by positivity : 0 < a^2)

private theorem scaled_op {n} (M : RMat 51 n) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (h : sq (fun i k => a*M i k) ≤ (a*b)^2) : ‖matCLM M‖ ≤ b := by
  apply opNorm_le_of_sum_sq M hb
  rw [Finset.sum_comm]
  apply scaled_le ha hb
  simpa only [sq,mul_pow,Finset.mul_sum] using h

namespace Cert
variable {d : Cert} {m : Enclosure} {I : N2ActiveIntegralsR} {b : ℤ}

def nominal (d : Cert) (m : Enclosure) : RMat 51 51 :=
  fun i k => combination (project d.P d.J) (fun a => m.v a) i k / Jscale

private theorem defect_identity (h : d.Algebra) :
    sq (fun i k => (Jscale:ℝ)*((1:RMat 51 51) - d.nominal m) i k) = d.defect m := by
  let A := project d.P d.J
  let x : Idx → ℝ := fun a => m.v a
  have hJ : (Jscale:ℝ) ≠ 0 := by norm_num [Jscale,D,C,S]
  have he (i k : Idx) : (Jscale:ℝ)*((1:RMat 51 51) - d.nominal m) i k =
      (if i = k then (Jscale:ℝ) else 0) - combination A x i k := by
    rw [Matrix.sub_apply, Matrix.one_apply, mul_sub, mul_ite, mul_one, mul_zero]
    exact congrArg (_ - ·) (mul_div_cancel₀ _ hJ)
  simp_rw [he]
  rw [sq_defect, gram_value, defect, h.G_eq, h.trace_eq, sumZ_eq]
  have ht : ∑ i, combination A x i i = ∑ a, (d.traceJ a:ℝ)*m.v a := by
    simp only [traceJ, combination, A, x, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [ht]
  push_cast
  rfl

theorem jacobian_bound (h : d.Algebra) (hb : d.Bounds m b)
    (hm : m.Holds (n2ParamVec I)) :
    ‖matCLM (1 - d.pre * d.jacobian I)‖ ≤ 44/100 := by
  have hJ : 0 < (Jscale:ℝ) := by norm_num [Jscale,D,C,S]
  have hc : ‖matCLM (1 - d.nominal m)‖ ≤ 1/10000 := by
    apply scaled_op _ _ _ hJ (by norm_num)
    rw [defect_identity h]
    have hi : (d.defect m:ℝ) * 10000^2 ≤ (Jscale:ℝ)^2 := by exact_mod_cast hb.1
    linarith
  have hu : ‖matCLM (d.pre * d.jacobian I - d.nominal m)‖ ≤ 4399/10000 := by
    let y (a : Idx) := parameters I a - (m.v a:ℝ)
    have he (i k : Idx) : (Jscale:ℝ)*((d.pre*d.jacobian I - d.nominal m) i k) =
        combination (project d.P d.J) y i k := by
      rw [Matrix.sub_apply, mul_sub, ← d.j_real, nominal, mul_div_cancel₀ _ hJ.ne']
      simp only [combination, y, mul_sub, Finset.sum_sub_distrib]
    apply scaled_op _ _ _ hJ (by norm_num)
    simp_rw [he]
    refine (gram_le _ y hm.drift).trans ?_
    rw [← h.G_eq]
    have hi : (envelope d.G m.rad:ℝ) * 10000^2 ≤ (4399*(Jscale:ℝ))^2 := by
      exact_mod_cast hb.2.1
    linarith
  have he : matCLM (1-d.pre*d.jacobian I) =
      matCLM (1-d.nominal m) - matCLM (d.pre*d.jacobian I - d.nominal m) := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (1-d.pre*d.jacobian I) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (1-d.nominal m) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (d.pre*d.jacobian I - d.nominal m)
    rw [← map_sub, sub_sub_sub_cancel_right]
  rw [he]
  exact (norm_sub_le ..).trans ((add_le_add hc hu).trans (by norm_num))

theorem hessian_bound (h : d.Algebra) (hb : d.Bounds m b)
    (hm : m.Holds (n2ParamVec I)) :
    ‖matCLM (d.pre * n2QuadTensor I)‖ ≤ 1134/100 := by
  have hQ : 0 < (Qscale:ℝ) := by norm_num [Qscale,D,S]
  apply scaled_op _ _ _ hQ (by norm_num)
  let e := finFunctionFinEquiv.symm.trans (finTwoArrowEquiv Idx)
  have he : sq (fun i k => (Qscale:ℝ) * (d.pre * n2QuadTensor I) i k) =
      sq (combination (project d.P Q) (pquad I)) := by
    unfold sq
    refine Fintype.sum_equiv e _ _ fun k => Finset.sum_congr rfl fun i _ => ?_
    change ((Qscale:ℝ) * (d.pre * n2QuadTensor I) i k)^2 =
      (combination (project d.P Q) (pquad I) i ((e k).1, (e k).2))^2
    rw [Matrix.mul_apply, d.q_real I i (e k).1 (e k).2]
    rfl
  rw [he]
  refine (gram_le _ _ hm.full).trans ?_
  rw [← h.H_eq]
  have hi : (envelope d.H m.qrad:ℝ)*100^2 ≤ (1134*(Qscale:ℝ))^2 := by
    exact_mod_cast hb.2.2.1
  linarith

theorem source_bound (h : d.Algebra) (hb : d.Bounds m b) (hpos : 0 ≤ b)
    (hm : m.Holds (n2ParamVec I)) :
    ‖matCLM d.pre (n2RealPoly I d.center)‖ ≤ (1-44/100)*((b:ℝ)/100000000) := by
  have hf : 0 < (Fscale:ℝ) := by norm_num [Fscale,D,C,S]
  have hs (i : Idx) : |(Fscale:ℝ)*matCLM d.pre (n2RealPoly I d.center) i| ≤ d.resBound m i := by
    rw [← d.f_real I h]
    exact hm.res d i
  have hi : (∑ i, (d.resBound m i:ℝ)^2)*10000000000^2 ≤ (56*(b:ℝ)*Fscale)^2 := by
    have hu := hb.2.2.2
    rw [sumZ_eq] at hu
    exact_mod_cast hu
  have hnn : 0 ≤ (1-44/100)*((b:ℝ)/100000000) := by
    apply mul_nonneg (by norm_num); positivity
  apply le_of_pow_le_pow_left₀ two_ne_zero hnn
  rw [EuclideanSpace.real_norm_sq_eq]
  apply scaled_le hf hnn
  simp only [Finset.mul_sum, ← mul_pow]
  refine (Finset.sum_le_sum (fun i _ => sq_le_sq.mpr
    ((hs i).trans (le_abs_self _)))).trans ?_
  linarith

end Cert
end

end W4_CoupledCluster.CCN2ContinuousBranch
