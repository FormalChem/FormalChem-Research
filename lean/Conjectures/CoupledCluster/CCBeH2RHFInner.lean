import Conjectures.CoupledCluster.CCBeH2RHFCoreRadii1
import Conjectures.CoupledCluster.CCBeH2RHFCoreRadii2
import Conjectures.CoupledCluster.CCBeH2RHFCoreRadii3
import Conjectures.CoupledCluster.CCBeH2RHFCoreRadii4
import Conjectures.CoupledCluster.CCBeH2RHFRadii1
import Conjectures.CoupledCluster.CCBeH2RHFRadii2
import Conjectures.CoupledCluster.CCBeH2RHFRadii3
import Conjectures.CoupledCluster.CCBeH2RHFRadii4
import Conjectures.CoupledCluster.CCBeH2RHFRadii5
import Conjectures.CoupledCluster.CCBeH2RHFRadii6
import Conjectures.CoupledCluster.CCBeH2RHFRadii7
import Conjectures.CoupledCluster.CCBeH2RHFRadii8
import Conjectures.CoupledCluster.CCBeH2RHFRadii9
import Conjectures.CoupledCluster.CCBeH2RHFRadii10
import Conjectures.CoupledCluster.CCBeH2RHFInnerModel

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace W4_CoupledCluster.CCBeH2RHFBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm CCLocalTopologyAndBranches
open Function Set Metric Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace Precise
open CCBeH2Integrals.Sym

set_option exponentiation.threshold 100000
set_option maxHeartbeats 20000000

-- Only the irreps containing rotations enter the residual at zero.
private theorem all_rows (i : Fin 138) (h : restricted (Bank.representative i) = true) :
    verified i := by
  have cov : ∀ k, restricted (Bank.representative k) = true →
      k ∈ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 := by decide +kernel
  have hv : ∀ k ∈ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10, verified k := by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨checked1, checked2⟩, checked3⟩, checked4⟩, checked5⟩, checked6⟩,
      checked7⟩, checked8⟩, checked9⟩, checked10⟩
  exact hv i (cov i h)

theorem restore_mem {x y : ℝ} (hx : |x| ≤ 1) {p : PolyEnv} {u : TM} {a : ℕ}
    (hu : u.Mem x y) (h : p.check u = true) (ha : radius p u ≤ limit a) :
    (restore p a).Mem x y := by
  have hq := TM.mem_mul hx (TM.mem_row x p.quotient) (TM.mem_row x PolyEnv.t8)
  apply enlarge_mem (TM.mem_add (TM.mem_row x p.coeff) hq)
  rw [← sub_sub]
  exact (TM.rad_bound hx (TM.mem_sub (TM.mem_sub hu (TM.mem_row x p.coeff)) hq)
    (Bool.and_eq_true_iff.mp h).1).trans (by exact_mod_cast ha)

private theorem core_check (i j : AO) (h : i ≤ j) (he : irrep i = irrep j) :
    coreVerified (i,j) := by
  have cov : ∀ a b, a ≤ b → irrep a = irrep b →
      (a,b) ∈ coreRows1 ++ coreRows2 ++ coreRows3 ++ coreRows4 := by decide +kernel
  have hv : ∀ p ∈ coreRows1 ++ coreRows2 ++ coreRows3 ++ coreRows4, coreVerified p := by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨checkedCore1,checkedCore2⟩,checkedCore3⟩,checkedCore4⟩
  exact hv _ (cov i j h he)

theorem ht_mem {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) :
    (ht i j).Mem (coord z) (beh2SAOCoreH z i j) := by
  unfold ht
  split
  · rename_i he
    apply restore_mem (coord_bound hz) ((core i j).valid hz) (Bank.one_ok i j)
    rcases le_total i j with h|h
    · exact core_check i j h he
    · have hs : core i j = core j i := by
        rw [core,core,ite_eq_left he,ite_eq_left he.symm,min_comm,max_comm]
      have hp : Bank.coreEnv i j = Bank.coreEnv j i := by fin_cases i <;> fin_cases j <;> rfl
      have ht : coreBudget i j = coreBudget j i := by fin_cases i <;> fin_cases j <;> rfl
      rw [hs,hp,ht]
      exact core_check j i h he.symm
  · rename_i he
    rw [beh2SAOCoreH,core,ite_eq_right he]
    simpa [F.rat,F.const,K.rat] using zero_mem (coord z)

theorem gt_mem (hm : Bank.MixedChecks) {z : ℝ} (hz : z ∈ neighborhood) (i j k l : AO) :
    (gt i j k l).Mem (coord z) (beh2SAOERI z i j k l) := by
  unfold gt
  dsimp only
  split
  · rename_i ha
    split
    · rename_i hr
      let a := Bank.address (sort4 i j k l)
      have he : Bank.representative a = sort4 i j k l := Bank.represented i j k l ha
      have hc : Bank.twoCheck a = true := by
        by_cases hh : Bank.hasH (Bank.representative a) = true
        · by_cases ho : Bank.onlyH (Bank.representative a) = true
          · exact Bank.h_only a ho
          · exact hm a hh (Bool.eq_false_iff.mpr ho)
        · exact Bank.be_only a (Bool.eq_false_iff.mpr hh)
      have hv := all_rows a (by rw [he]; exact hr)
      unfold Bank.twoCheck at hc
      unfold verified at hv
      rw [he] at hc hv
      exact restore_mem (coord_bound hz) ((quartet (sort4 i j k l)).valid hz) hc hv
    · intro _
      refine ⟨_, TM.rep_row _ _,?_⟩
      have hd : (0:ℝ) < D := by norm_num [D]
      have h := mul_le_mul_of_nonneg_right (Bank.eri_sound hm hz i j k l).2 hd.le
      rw [← abs_of_pos hd, ← abs_mul, sub_mul, PolyEnv.eval, div_mul_cancel₀ _ hd.ne'] at h
      exact h.trans (by norm_num [D])
  · rename_i ha
    unfold Bank.allowedQ at ha
    rw [beh2SAOERI, quartet, ite_eq_right ha]
    simpa [F.rat,F.const,K.rat] using zero_mem (coord z)

variable {z : ℝ} (hz : z ∈ neighborhood)
include hz

theorem cm_mem (i j : AO) : (cm i j).Mem (coord z) (C z 0 i j) := by
  unfold cm
  split
  · exact ref_mem hz i j
  · rename_i h
    rw [C_block z 0 i j h]
    exact zero_mem _

private theorem dens_mem (i j : AO) : (dens i j).Mem (coord z) (density (C z 0) i j) := by
  have v (a : Fin 3) := TM.mem_mul (coord_bound hz) (cm_mem hz i (occupied a))
    (cm_mem hz j (occupied a))
  rw [dens,Series.memo_eq,id,density,Fin.sum_univ_three]
  have h := TM.mem_rat 2 (coord z)
  norm_num at h
  exact TM.mem_tighten (TM.mem_mul (coord_bound hz) h (TM.mem_add (TM.mem_add (v 0) (v 1)) (v 2)))

private theorem ft_mem (hm : Bank.MixedChecks) (i j : AO) :
    (ft i j).Mem (coord z) (fockSAO z (C z 0) i j) := by
  rw [ft,Series.memo_eq,id,fockSAO]
  apply TM.mem_tighten
  apply TM.mem_add (ht_mem hz i j)
  apply total_mem
  intro k
  apply total_mem
  intro l
  apply TM.mem_mul (coord_bound hz) (dens_mem hz k l)
  apply TM.mem_sub (gt_mem hm hz i j k l)
  have t := TM.mem_mul (coord_bound hz) (gt_mem hm hz i k l j) (TM.mem_rat (1/2) _)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at t
  simpa only [div_eq_mul_inv,one_mul] using t

theorem residual_mem (hm : Bank.MixedChecks) (a : AO) :
    (residual a).Mem (coord z) (beh2RHFResidual z 0 a) := by
  simp only [residual,Series.memo_eq,id,beh2RHFResidual,WithLp.ofLp_toLp,
    fockMO, Matrix.mul_apply,Matrix.transpose_apply]
  apply total_mem
  intro j
  split
  · apply TM.mem_mul (coord_bound hz) _ (cm_mem hz j _)
    apply total_mem
    intro i
    split
    · exact TM.mem_mul (coord_bound hz) (cm_mem hz i _) (ft_mem hz hm i j)
    · rename_i he
      rw [C_block _ _ _ _ he,zero_mul]
      exact zero_mem _
  · rename_i he
    rw [C_block _ _ _ _ he,mul_zero]
    exact zero_mem _

attribute [local irreducible] residual beh2RHFResidual pre pt in
theorem small (hm : Bank.MixedChecks) (m : Fin 8) :
    ‖matCLM (pre m) (beh2RHFResidual z 0)‖ ≤ (1-1/4)*innerRadius := by
  let v := matCLM (pre m) (beh2RHFResidual z 0)
  have hv (i : AO) : (innerModel m i).Mem (coord z) (v i) := by
    have apply_matrix (M : Mat) (x : V) : matCLM M x i = ∑ j, M i j * x j := rfl
    unfold v innerModel
    rw [apply_matrix]
    exact total_mem (f := fun j => (pt m i j).mul (residual j))
      (g := fun j => pre m i j * beh2RHFResidual z 0 j)
      (fun j => TM.mem_mul (coord_bound hz) (pt_mem _ m i j) (residual_mem hz hm j))
  have hd : (0:ℝ) < D := by norm_num [D]
  have hb (i : AO) : |v i * D| ≤ (innerRad m i:ℝ) := by
    have hx := coord_bound hz
    have hq := TM.mem_mul hx (TM.mem_row _ (innerQuot m i)) (TM.mem_row _ PolyEnv.t8)
    have h := TM.rad_bound hx (TM.mem_sub (hv i) hq) ((inner_ok m).1 i)
    have hg := (TM.rep_row (coord z) (innerQuot m i)).bound hx
    have hh := (mul_le_of_le_one_right (abs_nonneg _) (PolyEnv.t8_le hx)).trans hg
    rw [← abs_mul] at hh
    rw [sub_mul,mul_right_comm (_ / (D:ℝ)), div_mul_cancel₀ _ hd.ne'] at h
    have ht := (abs_add_le _ _).trans (add_le_add h hh)
    rw [sub_add_cancel] at ht
    rw [innerRad,Int.cast_add]
    exact ht
  have hs : (∑ i, ((innerRad m i):ℝ)^2) * 4000000000^2 ≤ (315*(D:ℝ))^2 := by
    rw [Fin.sum_univ_seven]
    exact_mod_cast (inner_ok m).2
  apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num [innerRadius])
  rw [EuclideanSpace.real_norm_sq_eq]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (D:ℝ)^2 by positivity)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => show v i ^ 2 * (D:ℝ)^2 ≤ (innerRad m i:ℝ)^2 by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2)).trans ?_
  unfold innerRadius
  linarith only [hs]

end Precise

end
end W4_CoupledCluster.CCBeH2RHFBranch
