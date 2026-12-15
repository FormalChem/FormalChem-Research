import Conjectures.CoupledCluster.CCN2ContinuousBranchModel

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open CCMajorant CCLocalTopologyAndBranches
noncomputable section

def majorant (b : ℤ) (h : 0 ≤ b) : QuarticMajorant :=
  ⟨b/100000000,81/4,0,0,by positivity,by norm_num,by norm_num,by norm_num,by norm_num⟩

def tubeMajorant := majorant 1400000 (by decide)
def pointMajorant := majorant 4 (by decide)

private theorem inverse_le {A P : RMat 51 51} {e : E 51 ≃L[ℝ] E 51}
    (he : e.toContinuousLinearMap = matCLM A)
    (hd : ‖matCLM (1-P*A)‖ ≤ 44/100) (x : E 51) :
    (1-44/100)*‖e.symm x‖ ≤ ‖matCLM P x‖ := by
  have hr : matCLM (1-P*A) (e.symm x) = e.symm x - matCLM P x := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (1-P*A) _ = _
    rw [map_sub,map_one,map_mul]
    change e.symm x - matCLM P (matCLM A (e.symm x)) = _
    rw [← he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  have hi := ((matCLM (1-P*A)).le_opNorm (e.symm x)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [hr] at hi
  linarith [norm_le_norm_sub_add (e.symm x) (matCLM P x)]

private def precompose (e : E 51 ≃L[ℝ] E 51) (T : Deriv 51 2) : Deriv 51 2 :=
  e.symm.toContinuousLinearMap.compContinuousMultilinearMap T

private theorem prec_apply (e : E 51 ≃L[ℝ] E 51) (T : Deriv 51 2) (v) :
    precompose e T v = e.symm (T v) := rfl

theorem projected_majorant (I : N2ActiveIntegralsR) (c : E 51) (P : RMat 51 51)
    (b : ℤ) (h : 0 ≤ b)
    (hd : ‖matCLM (1-P*(n2LinMat I + n2QuadJac I c))‖ ≤ 44/100)
    (hF : ‖matCLM P (n2RealPoly I c)‖ ≤ (1-44/100)*((b:ℝ)/100000000))
    (hQ : ‖matCLM (P*n2QuadTensor I)‖ ≤ 1134/100) :
    BoundedAt (n2CCD_R I) c (majorant b h) := by
  obtain ⟨e,he,_,_⟩ := approximate_inverse _ _ hd (by norm_num)
  refine ⟨e, n2RealPoly I c, precompose e (tensorMap (n2QuadTensor I)), 0, 0,
    le_of_mul_le_mul_left ((inverse_le he hd _).trans hF) (by norm_num), ?_,
    by norm_num [majorant], by norm_num [majorant], ?_⟩
  · apply ContinuousMultilinearMap.opNorm_le_bound (majorant b h).hM₂
    intro v
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1-44/100 by norm_num)
    rw [prec_apply]
    apply (inverse_le he hd _).trans
    have hp : matCLM P (tensorMap (n2QuadTensor I) v) =
        tensorMap (P * n2QuadTensor I) v := by
      ext i
      change ∑ j, P i j * tensorMap (n2QuadTensor I) v j = _
      simp only [tensorMap_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hp, ← mul_assoc]
    refine ((tensorMap (k := 2) (P * n2QuadTensor I)).le_opNorm v).trans ?_
    refine mul_le_mul_of_nonneg_right ((norm_tensorMap_le _).trans (hQ.trans ?_))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    norm_num [majorant]
  · intro t
    rw [n2CCD_R_eq_n2RealPoly, n2RealPoly_shift_tensor, ← he]
    simp only [zero_apply, smul_zero, add_zero, map_smul,
      prec_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

theorem uniform {F : ℝ → E 51 → E 51} {O : Set ℝ} {c : E 51}
    {M : QuarticMajorant} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hp : M.phi r < 0) (hd : M.psiDeriv r < 1) (hq : M.phi R < 0)
    (h : ∀ x ∈ O, BoundedAt (F x) c M) :
    UniformMajorantOn F O c r R := by
  apply UniformMajorantOn.of_preconditioned hr hrR
  intro x hx
  obtain ⟨A,b,U,V,W,hb,hu,hv,hw,he⟩ := h x hx
  exact ⟨PreconditionedCCMap.ofMultilinear M b A U V W hb hu hv hw, he, hp, hd, hq⟩

end

end W4_CoupledCluster.CCN2ContinuousBranch
