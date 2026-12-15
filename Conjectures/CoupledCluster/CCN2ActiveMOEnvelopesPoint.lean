import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesChecks
import Conjectures.CoupledCluster.CCN2RHFBranchLocal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed CCRealSlaterCondonBridge
noncomputable section

theorem point_mem : (2068/1000 : ℝ) ∈ subNeighborhood 0 := by
  norm_num [subNeighborhood,subCenterQ,subHalfQ]

theorem ptNum_exact (l : List ℤ) :
    TM.value (8/77) l * (77:ℝ)^l.length = (ptNum l : ℝ)*77 := by
  induction l with
  | nil => simp [TM.value,ptNum]
  | cons a l ih =>
    simp only [List.length_cons,TM.value,ptNum,Int.cast_add,Int.cast_mul,
      Int.cast_pow,Int.cast_ofNat,pow_succ]
    linear_combination 8 * ih

theorem pt_sound {w : Witness} {n : ℤ} {tol : ℕ} {y : ℝ}
    {t : TM} (hm : t.Mem (coordSub 0 (2068/1000)) y) (hw : w.check t = true) (hc : ptOK w n tol = true) (ht : 0 < tol) :
    |y - (n:ℝ)/1000000000000| ≤ 1/(tol:ℝ) := by
  have he : coordSub 0 (2068/1000) = 8/77 := by norm_num [coordSub,subCenterQ,subHalfQ]
  rw [he] at hm
  simp only [Witness.check,N2TM.forceTM_eq,Bool.and_eq_true_iff,decide_eq_true_eq] at hw
  have hv : |y*D - TM.value (8/77) w.coeff| ≤ (w.error:ℝ) := by
    have h := TM.rad_bound (show |(8/77:ℝ)| ≤ 1 by norm_num)
      (TM.mem_sub hm (TM.mem_row _ w.coeff)) hw.1
    rw [sub_mul,div_mul_cancel₀ _ (by norm_num [D])] at h
    exact h.trans (Int.cast_le.mpr hw.2)
  let d := (77:ℝ)^w.coeff.length
  have hd : 0 < d := by unfold d; positivity
  have hD : (0:ℝ) < D := by norm_num [D]
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hb : (|((ptNum w.coeff : ℝ)*77*scale - (n:ℝ)*D*d)| +
      (w.error:ℝ)*d*scale) * tol ≤ (D:ℝ)*d*scale := by
    unfold ptOK at hc
    dsimp only at hc
    unfold d
    exact_mod_cast of_decide_eq_true hc
  have hp := ptNum_exact w.coeff
  change TM.value (8/77) w.coeff * d = _ at hp
  rw [← hp] at hb
  have hm' := mul_le_mul_of_nonneg_right hv (mul_pos hd hs).le
  rw [← abs_of_pos (mul_pos hd hs),← abs_mul] at hm'
  rw [abs_of_pos (mul_pos hd hs)] at hm'
  have ha := (abs_add_le (TM.value (8/77) w.coeff*d*scale - (n:ℝ)*D*d)
    ((y*D - TM.value (8/77) w.coeff)*(d*scale))).trans (add_le_add le_rfl hm')
  rw [show TM.value (8/77) w.coeff*d*scale - (n:ℝ)*D*d +
      (y*D - TM.value (8/77) w.coeff)*(d*scale) =
      (y - (n:ℝ)/1000000000000) * ((D:ℝ)*d*scale) by unfold scale; push_cast; ring,
      abs_mul, abs_of_pos (mul_pos (mul_pos hD hd) hs), ← mul_assoc (w.error:ℝ)] at ha
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hD hd) hs)
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans hb

end
end W4_CoupledCluster.CCN2RHFBranch
