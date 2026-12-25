module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearConfig

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open Rotation OAI.CoulombAtom MeasureTheory Filter Slater Universal RealHamiltonian SublinearCoulomb
open scoped Topology Real ENNReal
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

variable {u : ℝ} {x : Space} {N : ℕ}

def innerCut (u : ℝ) (y : Space) := min (max (2 - ‖y‖/u) 0) 1

def screen (u : ℝ) (x y : Space) := innerCut u y * (‖x‖/‖y-x‖)

theorem innerCut_range (u : ℝ) (y : Space) : innerCut u y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem innerCut_zero (hu : 0 < u) {y : Space} (hy : 2*u ≤ ‖y‖) : innerCut u y = 0 := by
  have h := (le_div_iff₀ hu).mpr hy
  simp [innerCut,max_eq_right (sub_nonpos.mpr h)]

theorem innerCut_one (hu : 0 < u) {y : Space} (hy : ‖y‖ ≤ u) : innerCut u y = 1 := by
  have h := (div_le_one hu).mpr hy
  exact min_eq_right ((show 1 ≤ 2-‖y‖/u by linarith).trans (le_max_left _ _))

def ratio (x y : Space) := ‖x‖ / max ‖y-x‖ (‖x‖/2)

private theorem ratio_eq (hu : 0 < u) (hx : 4*u ≤ ‖x‖) (y : Space) :
    screen u x y = innerCut u y * ratio x y := by
  rcases le_or_gt (2*u) ‖y‖ with h|h
  · simp only [screen,innerCut_zero hu h,zero_mul]
  have hl : ‖x‖/2 ≤ ‖y-x‖ := by
    rw [norm_sub_rev]
    linarith only [hx,h,norm_sub_norm_le x y]
  rw [screen,ratio,max_eq_left hl]

private theorem ratio_bound (hu : 0 < u) (hx : 4*u ≤ ‖x‖) (y : Space) : |ratio x y| ≤ 2 := by
  have h := le_max_right ‖y-x‖ (‖x‖/2)
  unfold ratio
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by linarith)]
  linarith

private theorem ratio_diff (hu : 0 < u) (hx : 4*u ≤ ‖x‖) (y z : Space) :
    |ratio x y - ratio x z| ≤ ‖y-z‖ / u := by
  let a := max ‖y-x‖ (‖x‖/2)
  let b := max ‖z-x‖ (‖x‖/2)
  have ha : ‖x‖/2 ≤ a := le_max_right _ _
  have hb : ‖x‖/2 ≤ b := le_max_right _ _
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hd : |b-a| ≤ ‖y-z‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans
      ((abs_norm_sub_norm_le (y-x) (z-x)).trans_eq (by rw [sub_sub_sub_cancel_right]))
  have hm : ‖x‖*u ≤ a*b := by
    nlinarith only [mul_le_mul ha hb (by positivity) ha'.le,
      mul_le_mul_of_nonneg_left hx (norm_nonneg x)]
  change |‖x‖/a - ‖x‖/b| ≤ _
  rw [div_sub_div _ _ ha'.ne' hb'.ne',mul_comm a,← mul_sub,abs_div,abs_mul,
    abs_norm,abs_of_pos (mul_pos ha' hb'),div_le_div_iff₀ (by positivity) hu]
  calc
    _ = ‖x‖ * u * |b-a| := by ring
    _ ≤ a*b*‖y-z‖ := mul_le_mul hm hd (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem screen_lipschitz (hu : 0 < u) (hx : 4*u ≤ ‖x‖) :
    LipschitzWith (NNReal.mk (3/u) (by positivity)) (screen u x) := by
  have hi : LipschitzWith (NNReal.mk (1/u) (by positivity)) (innerCut u) := by
    refine LipschitzWith.min_const (LipschitzWith.max_const ?_ 0) 1
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,sub_sub_sub_cancel_left,← sub_div,abs_div,
      abs_of_pos hu,dist_eq_norm,NNReal.coe_mk]
    rw [abs_sub_comm,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hu.le
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hc := hi.dist_le_mul y z
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_mk] at hc
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_mk,ratio_eq hu hx,ratio_eq hu hx,
    show innerCut u y * ratio x y - innerCut u z * ratio x z =
      (innerCut u y - innerCut u z)*ratio x y + innerCut u z*(ratio x y-ratio x z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (innerCut_range u z).1]
  exact (add_le_add (mul_le_mul hc (ratio_bound hu hx y) (abs_nonneg _) (by positivity))
    (mul_le_mul (innerCut_range u z).2 (ratio_diff hu hx y z) (abs_nonneg _) zero_le_one)).trans_eq
      (by ring)

theorem screen_support (hu : 0 < u) (x : Space) :
    tsupport (screen u x) ⊆ Metric.closedBall 0 (2*u) := by
  refine closure_minimal (fun y h => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hy
  exact h (by simp [screen,innerCut_zero hu hy.le])

theorem screen_gradient (hu : 0 < u) (hx : 4*u ≤ ‖x‖) :
    (∫ y, ‖fderiv ℝ (screen u x) y‖^2) ≤ 96*π*u := by
  let B := Metric.closedBall (0:Space) (2*u)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hi := (integrableOn_const (μ := volume) (C := (3/u)^2)
    (s := B) hB.measure_lt_top.ne).integrable_indicator hB.measurableSet
  have he : ∀ y, ‖fderiv ℝ (screen u x) y‖^2 ≤ B.indicator (fun _ => (3/u)^2) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_fderiv_le_of_lipschitz ℝ (screen_lipschitz hu hx)) _
    have hn : y ∉ tsupport (screen u x) := fun h => hy (screen_support hu x h)
    rw [Set.indicator_of_notMem hy,fderiv_of_notMem_tsupport ℝ hn,norm_zero]
    norm_num
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hi (ae_of_all _ he)).trans_eq ?_
  rw [integral_indicator hB.measurableSet,setIntegral_const,smul_eq_mul,measureReal_def,
    EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring


theorem screen_compact (hu : 0 < u) (x : Space) : HasCompactSupport (screen u x) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (screen_support hu x)

theorem screen_newton (hu : 0 < u) (hx : 4*u ≤ ‖x‖) (F : fermionGraph N) :
    massAt F u ≤ ∫ y, screen u x y ∂radialize (marginal F) := by
  have hl := screen_lipschitz hu hx
  have hi := hl.continuous.integrable_of_hasCompactSupport
    (μ := radialize (marginal F)) (screen_compact hu x)
  rw [radialize,integrable_map_measure hl.continuous.aestronglyMeasurable
    measurable_rotate.aemeasurable] at hi
  change Integrable (fun z => screen u x (rotate z)) ((marginal F).prod law) at hi
  rw [massAt_eq,cumulative_indicator,radialize,integral_map measurable_rotate.aemeasurable
    hl.continuous.aestronglyMeasurable,integral_prod _ hi]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => by dsimp; split <;> norm_num)
    hi.integral_prod_left ?_
  filter_upwards [(marginal_ac F).ae_le (volume.ae_ne 0)] with y hy
  by_cases h : ‖y‖ ≤ u
  · have h₁ (g : Rotation.G) : screen u x (rotate (y,g)) = ‖x‖ * (1/‖Rotation.act g y - x‖) := by
      rw [screen,innerCut_one hu (by simpa [rotate,Rotation.norm_act] using h),one_mul,
        mul_one_div]
      rfl
    simp_rw [ite_eq_left h,h₁]
    rw [integral_const_mul,shell_average x hy,max_eq_left (by linarith),mul_one_div,
      div_self (by linarith)]
  rw [ite_eq_right h]
  exact integral_nonneg fun _ => mul_nonneg (innerCut_range _ _).1
    (div_nonneg (norm_nonneg _) (norm_nonneg _))

theorem screen_dual (hu : 0 < u) (hx : 4*u ≤ ‖x‖) (F : fermionGraph N)
    {δ : ℝ} (hd : 0 < δ) (X : Configuration N) :
    |(∫ y, screen u x y ∂smear X δ) - ∫ y, screen u x y ∂radialize (marginal F)| ≤
      7 * √(u * discrepancy F δ X) := by
  have hf := smear_finite (radial_bound (marginal_ac F) (marginal_attraction F).1) X hd
  refine (coulomb_dual hf (screen_compact hu x) (screen_lipschitz hu hx)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (screen_gradient hu hx))
    (by positivity)).trans ?_
  have hp := discrepancy_nonneg F hd X
  change √(discrepancy F δ X / (2*π)) * _ ≤ _
  rw [← Real.sqrt_mul (by positivity),show discrepancy F δ X / (2*π)*(96*π*u) =
    48*(u*discrepancy F δ X) by field_simp; ring,Real.sqrt_mul (by norm_num)]
  exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (by positivity)

theorem screen_points (hu : 0 < u) (hx : 4*u ≤ ‖x‖) (F : fermionGraph N)
    {δ : ℝ} (hd : 0 < δ) (X : Configuration N) :
    massAt F u - 3*N*δ/u - 7*√(u*discrepancy F δ X) ≤ ∑ j, screen u x (X j) := by
  have hl := screen_lipschitz hu hx
  have hi j := hl.continuous.integrable_of_hasCompactSupport
    (μ := hpsSphere (X j) δ) (screen_compact hu x)
  have hs j : (∫ y, screen u x y ∂hpsSphere (X j) δ) ≤ screen u x (X j) + 3/u*δ := by
    have h := integral_mono_ae (hi j) (integrable_const (screen u x (X j) + 3/u*δ)) (by
      filter_upwards [shell_support (X j) hd] with y hy
      have he := hl.dist_le_mul y (X j)
      rw [Real.dist_eq,dist_eq_norm,hy,NNReal.coe_mk] at he
      linarith only [(abs_le.mp he).2])
    simpa using h
  have h := (abs_le.mp (screen_dual hu hx F hd X)).1
  rw [smear,integral_finsetSum_measure (fun j _ => hi j)] at h
  have hs' := Finset.sum_le_sum (s := Finset.univ) fun j _ => hs j
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs'
  rw [show (N:ℝ)*(3/u*δ) = 3*N*δ/u by ring] at hs'
  linarith only [hs',h,screen_newton hu hx F]

end
end AtomicIonization.Unconditional.Screening
