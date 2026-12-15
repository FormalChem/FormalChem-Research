import Conjectures.CoupledCluster.CCN2RHFBranchChecks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCIntervalNorm CCN2Integrals CCBeH2Integrals.Packed
open Metric Set Function Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section

abbrev Op := V →L[ℝ] V
def direction (j : Pair) : V := EuclideanSpace.single j 1
def pre (s b : Pair) : Op := matCLM (fun i j => (preZ s b i j : ℝ) / D)

theorem component {v : V} {r : ℝ} (h : v ∈ closedBall 0 r) (i : Pair) : |v i| ≤ r := by
  rw [mem_closedBall,dist_zero_right] at h
  simpa using (PiLp.norm_apply_le v i).trans h

theorem norm2 {v : V} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |v i| ≤ r) :
    ‖v‖ ≤ 2*r := by
  have hs (i : Pair) := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simp only [sq_abs] at hs
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  nlinarith [hs 0, hs 1]

theorem radius_pos (b : Pair) : 0 < radius b := by
  fin_cases b <;> norm_num [radius,acc,scale]

theorem radius_le (b : Pair) : radius b ≤ 2 / 10000000000 := by
  fin_cases b <;> norm_num [radius,acc,scale]

theorem radius_lt (b : Pair) : radius b < outer :=
  (radius_le b).trans_lt (by norm_num [outer])

theorem columns (L : Op) : matCLM (fun i j => L (direction j) i) = L := by
  let M : Matrix Pair Pair ℝ := fun i j => L (direction j) i
  have he (j : Pair) : matCLM M (direction j) = L (direction j) := by
    ext i
    change (M *ᵥ (direction j).ofLp) i = _
    simp [mulVec,dotProduct,direction,M]
  change matCLM M = L
  apply ContinuousLinearMap.ext
  intro v
  rw [← (EuclideanSpace.basisFun Pair ℝ).sum_repr v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,EuclideanSpace.basisFun_apply]
  rw [show EuclideanSpace.single j (1:ℝ) = direction j from rfl, he]

theorem op_le (L : Op) (h : ∀ i j, |L (direction j) i| ≤ 1/4) : ‖L‖ ≤ 1/2 := by
  rw [← columns L]
  apply opNorm_le_of_sum_sq _ (by norm_num)
  have hh (i j : Pair) := pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  simp only [sq_abs] at hh
  simp only [Fin.sum_univ_two]
  linarith only [hh 0 0, hh 0 1, hh 1 0, hh 1 1]

-- The Euclidean norm of a two-component residual is at most sqrt(2) times
-- its largest component. Each component is at most a third of the radius.
theorem residual_le {b : Pair} {v : V} (h : ∀ i, |v i| ≤ radius b / 3) :
    ‖v‖ ≤ (1-1/2)*radius b := by
  have hr := radius_pos b
  have hs (i : Pair) := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simp only [sq_abs] at hs
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by linarith)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  nlinarith [hs 0,hs 1]

private theorem factors {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X]
    {P J : X →L[ℝ] X} (h : ‖(1 : X →L[ℝ] X) - P.comp J‖ ≤ 1/2) :
    Injective P ∧ J.IsInvertible := by
  have hu : IsUnit (P.comp J) := by
    have hu := isUnit_one_sub_of_norm_lt_one (h.trans_lt (by norm_num))
    rwa [sub_sub_cancel] at hu
  obtain ⟨u, hu⟩ := hu
  have bij : Bijective (P ∘ J) := by
    change Bijective (P.comp J)
    rw [← hu]
    exact (ContinuousLinearEquiv.ofUnit u).bijective
  have inj : Injective J := Injective.of_comp bij.1
  have sur : Surjective P := Surjective.of_comp bij.2
  have sj := (LinearMap.injective_iff_surjective (f := J.toLinearMap)).mp inj
  exact ⟨(LinearMap.injective_iff_surjective (f := P.toLinearMap)).mpr sur,
    ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨inj,sj⟩).toContinuousLinearEquiv, rfl⟩⟩

theorem isolate (b : Pair) (F : V → V) (P : Op)
    (hF : ∀ x ∈ closedBall (0 : V) outer, DifferentiableAt ℝ F x)
    (hout : ∀ x ∈ closedBall (0 : V) outer, ‖(1:Op) - P.comp (fderiv ℝ F x)‖ ≤ 1/2)
    (hin : ‖P (F 0)‖ ≤ (1-1/2)*radius b) :
    ∃ x ∈ closedBall (0 : V) (radius b), F x = 0 ∧ (fderiv ℝ F x).IsInvertible ∧
      ∀ y ∈ closedBall (0 : V) outer, F y = 0 → y = x := by
  let T : V → V := fun x => x - P (F x)
  let S := closedBall (0 : V) outer
  have hd (x : V) (hx : x ∈ S) : HasFDerivWithinAt T ((1:Op) - P.comp (fderiv ℝ F x)) S x :=
    ((hasFDerivAt_id x).sub (P.hasFDerivAt.comp x
      (hF x hx).hasFDerivAt)).hasFDerivWithinAt
  have lip (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      ‖T x - T y‖ ≤ 1/2 * ‖x - y‖ :=
    (convex_closedBall (0 : V) outer).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hd hout hy hx
  have sub : closedBall (0 : V) (radius b) ⊆ S :=
    closedBall_subset_closedBall (radius_lt b).le
  have hzero : (0 : V) ∈ closedBall (0 : V) (radius b) := by simpa using (radius_pos b).le
  have hmaps : MapsTo T (closedBall (0 : V) (radius b)) (closedBall 0 (radius b)) := by
    intro x hx
    have hx' : ‖x‖ ≤ (radius b) := by simpa using hx
    have norm0 : ‖T 0‖ ≤ (1-1/2)*(radius b) := by simpa [T] using hin
    have ht := (norm_le_norm_sub_add (T x) (T 0)).trans
      (add_le_add (lip x (sub hx) 0 (sub hzero)) norm0)
    rw [sub_zero] at ht
    simpa only [mem_closedBall, dist_zero_right] using
      (show ‖T x‖ ≤ (radius b) by linarith)
  let K : NNReal := ⟨1/2, by norm_num⟩
  have hl : LipschitzOnWith K T (closedBall 0 (radius b)) :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy => lip x (sub hx) y (sub hy)
  have hc : ContractingWith K (hmaps.restrict _ _ _) :=
    ⟨by change (1:ℝ)/2 < 1; norm_num, hl.mapsToRestrict hmaps⟩
  obtain ⟨x, hx, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps hc hzero (edist_ne_top _ _)
  have inj := (factors (hout x (sub hx))).1
  have he : F x = 0 := by
    apply inj
    rw [map_zero]
    exact sub_eq_self.mp hfix.eq
  refine ⟨x,hx,he,(factors (hout x (sub hx))).2,?_⟩
  intro y hy hroot
  have hu := lip y hy x (sub hx)
  rw [hfix.eq, show T y = y by simp [T,hroot]] at hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

end
end W4_CoupledCluster.CCN2RHFBranch
