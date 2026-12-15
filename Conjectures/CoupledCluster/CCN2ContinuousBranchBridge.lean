import Conjectures.CoupledCluster.CCN2ContinuousBranchGeometry
import Conjectures.CoupledCluster.CCN2ContinuousBranchKantorovich
import Conjectures.CoupledCluster.CCN2ContinuousBranchSound
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Metric Set Function CCLocalTopologyAndBranches CCMajorant CCN2Integrals
open CCN2RHFBranch (n2ActiveIntegralsR n2Param_env n2RealPoly_smooth
  n2Active_h_2068 n2Active_eri_2068)
open CCN2ActiveBridge (mo n2CCD n2068_ccd_open_ball_root)

noncomputable section

def equations (R : ℝ) := n2CCD_R (n2ActiveIntegralsR R)

theorem equations_smooth :
    ContDiffOn ℝ 1 (uncurry equations) (n2Neighborhood ×ˢ univ) := by
  have h : uncurry equations = (fun x : ℝ × E 51 =>
      n2RealPoly (n2ActiveIntegralsR x.1) x.2) :=
    funext fun _ => n2CCD_R_eq_n2RealPoly ..
  rw [h]
  exact n2RealPoly_smooth

theorem Cert.bounded {d : Cert} {m : Enclosure} {I : N2ActiveIntegralsR} {b : ℤ}
    (h : d.Algebra) (hb : d.Bounds m b) (hp : 0 ≤ b) (hm : m.Holds (n2ParamVec I)) :
    BoundedAt (n2CCD_R I) (location d) (majorant b hp) :=
  projected_majorant _ d.center d.pre _ hp (Cert.jacobian_bound h hb hm)
    (Cert.source_bound h hb hp hm) (Cert.hessian_bound h hb hm)

theorem patch_majorant (i : Patch) (h : (certificate i).Algebra)
    (hb : (certificate i).Bounds (model i) 1400000) (R : ℝ) (hr : R ∈ patch i) :
    BoundedAt (equations R) (center i) tubeMajorant :=
  Cert.bounded h hb (by decide)
    (model_holds i hr _ fun j => (n2Param_env (patch_subset i hr) j).2)

def Branch (t : ℝ → E 51) : Prop :=
  CoveredRootBranch equations patch center (fun _ => 2/100) (fun _ => 7/100) t ∧
  ContDiffOn ℝ 1 t (Icc (190/100) (250/100)) ∧
  (∀ R ∈ ⋃ i, patch i, HasFDerivAt t (implicitBranchDerivative equations R (t R)) R) ∧
  ∀ R ∈ Icc (190/100) (250/100), equations R (t R) = 0

theorem assemble (h : ∀ i, (certificate i).Algebra ∧
    (certificate i).Bounds (model i) 1400000) : ∃ t, Branch t := by
  have cert (i : Patch) :
      UniformMajorantOn equations (patch i) (center i) (2/100) (7/100) := by
    refine uniform (by norm_num) (by norm_num) ?_ ?_ ?_
      (patch_majorant i (h i).1 (h i).2)
    all_goals norm_num [tubeMajorant, majorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]
  have hs (i : Patch) : patch i ×ˢ closedBall (center i) (7/100) ⊆
      n2Neighborhood ×ˢ univ :=
    fun _ hx => ⟨subNeighborhood_subset _ (subInterval_subset _ (patch_subset i hx.1)),
      mem_univ _⟩
  have ht := global_C1_branch_of_preconditioned_cover (N := 19) edge
    (F := equations) (V := patch) (c := center) (r := fun _ => 2/100) (R := fun _ => 7/100)
    (W := fun _ => n2Neighborhood ×ˢ univ) subinterval (fun _ => isOpen_Ioo)
    chain (by intro; norm_num) (fun _ => isOpen_Ioo.prod isOpen_univ) hs
    (fun _ => equations_smooth) cert overlap
  rw [show edge 0 = 190/100 by norm_num [edge],
      show edge (Fin.last 20) = 250/100 by norm_num [edge]] at ht
  exact ht

private theorem point_holds {I : N2ActiveIntegralsR}
    (hh : ∀ j, |I.h j - (ofIntegerN2 mo).h j| ≤ 1/250000000)
    (hg : ∀ k, |n2ERIVal I k - n2ERIVal (ofIntegerN2 mo) k| ≤ 1/1000000000) :
    point.Holds (n2ParamVec I) := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro a
  cases a using Fin.addCases (m := 6) (n := 45) with
  | left j =>
    have h := mul_le_mul_of_nonneg_left (hh j) (by norm_num [D] : (0:ℝ) ≤ D)
    simp only [point, n2ParamVec, refNum, Fin.append_left, mul_zero, Finset.sum_const_zero,
      sub_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    change (D:ℝ) * |I.h j - (mo.h j:ℝ) / 1000000000000| ≤ _ at h
    rw [← abs_of_pos (by norm_num [D] : (0:ℝ) < D), ← abs_mul, mul_sub] at h
    norm_num [D] at h ⊢
    convert h using 2; ring
  | right k =>
    have h := mul_le_mul_of_nonneg_left (hg k) (by norm_num [D] : (0:ℝ) ≤ D)
    simp only [point, n2ParamVec, refNum, Fin.append_right, mul_zero, Finset.sum_const_zero,
      sub_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [← abs_of_pos (by norm_num [D] : (0:ℝ) < D), ← abs_mul, mul_sub] at h
    norm_num [D,n2ERIVal,ofIntegerN2] at h ⊢
    convert h using 2; ring

private theorem small_root {I : N2ActiveIntegralsR}
    (ha : cert20.Algebra) (hb : cert20.Bounds point 4)
    (hm : point.Holds (n2ParamVec I)) :
    ∃ y ∈ closedBall (location cert20) (5/100000000), n2CCD_R I y = 0 := by
  have h : BoundedAt (n2CCD_R I) (location cert20) pointMajorant :=
    Cert.bounded ha hb (by decide) hm
  have hu : UniformMajorantOn (fun _ : ℝ => n2CCD_R I) univ
      (location cert20) (5/100000000) (7/100) := by
    refine uniform (M := pointMajorant) (by norm_num) (by norm_num) ?_ ?_ ?_ (fun _ _ => h)
    all_goals norm_num [pointMajorant, majorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]
  obtain ⟨y,hy,hz,_⟩ := hu.isolated_root 0 (mem_univ _)
  exact ⟨y,hy,hz⟩

theorem point_control (ha : cert20.Algebra) (hb : cert20.Bounds point 4)
    {t : ℝ → E 51} (ht : Branch t) (u : E 51)
    (hu : n2CCD mo u = 0) (hn : ‖u‖ < 40/100) :
    ‖t (2068/1000) - u‖ ≤ 1/10000000 := by
  obtain ⟨y,hy,hzy⟩ := small_root ha hb
    (point_holds (I := n2ActiveIntegralsR (2068/1000)) n2Active_h_2068 n2Active_eri_2068)
  obtain ⟨z,hz,hzz⟩ := small_root ha hb
    (point_holds (I := ofIntegerN2 mo) (by intro; norm_num) (by intro; norm_num))
  have hyp : y ∈ closedBall (center 5) (7/100) :=
    certified_overlap_of_dist (by linarith [point_to_patch]) hy
  have hyt := (ht.1.onChart 5).unique _ point_mem _ hyp hzy
  rw [n2CCD_R_ofInteger] at hzz
  obtain ⟨v,_,_,unique⟩ := n2068_ccd_open_ball_root
  have huv : u = v := unique _ (by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith) hu
  have hzv : z = v := unique _ (by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd := mem_closedBall_iff_norm.mp hz
    linarith [norm_le_norm_sub_add z (location cert20),point_to_zero]) hzz
  rw [← hyt, huv, ← hzv, ← dist_eq_norm]
  exact (dist_triangle_right y z (location cert20)).trans
    ((add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp hz)).trans (by norm_num))

end

end W4_CoupledCluster.CCN2ContinuousBranch
