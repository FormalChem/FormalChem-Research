module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Neighborhood
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Frame

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset Filter Topology
open LJ8RigidityUniqueness (frobSq)
namespace Pure3DLJ7
noncomputable section

def line (X D : Config 7) (t : ℝ) := X + t • D
theorem line_zero (X D : Config 7) : line X D 0 = X := by simp [line]



theorem smooth_energy {X : Config 7} (h : CollisionFree X) :
    ContDiffAt ℝ 2 (@ljEnergy 7) X := by
  unfold ljEnergy
  apply ContDiffAt.sum
  intro p hp
  have hq : ContDiffAt ℝ 2 (fun Y : Config 7 => sqDist Y p.1 p.2) X := by
    unfold sqDist; fun_prop
  have hi := hq.inv (h _ _ (mem_filter.mp hp).2.ne).ne'
  exact (hi.pow 6).sub (contDiffAt_const.mul (hi.pow 3))

theorem smooth_line (X V : Config 7) : ContDiffAt ℝ 2 (line X V) 0 := by
  unfold line; fun_prop

theorem line_hessian {X : Config 7} (h : CollisionFree X) (V : Config 7) :
    deriv (deriv (ljEnergy ∘ line X V)) 0 =
      fderiv ℝ (fderiv ℝ (@ljEnergy 7)) X V V := by
  have hd (t : ℝ) : HasDerivAt (line X V) V t := by
    have ht := ((hasDerivAt_id' t).smul_const V).const_add X
    rw [one_smul] at ht
    exact ht
  have hs : ContDiffAt ℝ 2 (@ljEnergy 7) (line X V 0) := by
    rw [line_zero]; exact smooth_energy h
  have he : deriv (ljEnergy ∘ line X V) =ᶠ[𝓝 0]
      fun t => fderiv ℝ (@ljEnergy 7) (line X V t) V := by
    filter_upwards [(smooth_line X V).continuousAt.tendsto.eventually
      (hs.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  have hf := ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hd 0)
  rw [he.deriv_eq]
  simpa only [Function.comp_apply,line_zero,map_zero,add_zero] using
    (hf.clm_apply (hasDerivAt_const (0:ℝ) V)).deriv


theorem stationary {X : Config 7} (h : Minimizer X) (Y : Config 7) :
    ∑ p ∈ unorderedPairs 7, Pure3DSubclusters.slope (sqDist X p.1 p.2) *
      (sqDist Y p.1 p.2 - sqDist X p.1 p.2 - sqDist (Y-X) p.1 p.2) = 0 := by
  let D := Y-X
  have e (i j : Fin 7) (t : ℝ) : sqDist (line X D t) i j =
      sqDist X i j + (sqDist Y i j - sqDist X i j - sqDist D i j)*t + sqDist D i j*t^2 := by
    simp only [line,D,sqDist,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), CollisionFree (line X D t) := by
    unfold CollisionFree
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases hn : i = j
    · simp [hn]
    have hc : ContinuousAt (fun t => sqDist (line X D t) i j) 0 := by
      simp_rw [e]; fun_prop
    exact (continuousAt_const.eventually_lt hc (by simpa only [line_zero] using h.1 i j hn)).mono
      fun _ ht _ => ht
  have hm : IsLocalMin (fun t => ljEnergy (line X D t)) 0 := by
    filter_upwards [hf] with t ht
    simpa only [line_zero] using h.2 _ ht
  apply hm.hasDerivAt_eq_zero
  unfold ljEnergy
  apply HasDerivAt.fun_sum
  intro p hp
  let x := sqDist X p.1 p.2
  let a := sqDist Y p.1 p.2 - x - sqDist D p.1 p.2
  let v := sqDist D p.1 p.2
  have hpoly : HasDerivAt (fun t => x + a*t + v*t^2) a 0 := by
    convert (((hasDerivAt_id (0:ℝ)).const_mul a).const_add x).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul v) using 1 <;> first | rfl | simp
  have hx : x ≠ 0 := (h.1 p.1 p.2 (mem_filter.mp hp).2.ne).ne'
  have hi := hpoly.inv (show x + a*0 + v*(0:ℝ)^2 ≠ 0 by simpa using hx)
  simp_rw [e]
  convert (hi.pow 6).sub ((hi.pow 3).const_mul 2) using 1
  · rfl
  · change Pure3DSubclusters.slope x * a = _
    norm_num [Pure3DSubclusters.slope]
    field_simp
    ring

/-- Quantitative growth on the fifteen-dimensional slice in the aligned ball. -/
theorem growth {X Y : Config 7} (h : Minimizer X) (hx : Near X) (hy : Near Y)
    (hd : Y - X ∈ LinearMap.ker constraints) :
    ljEnergy X + frobSq (Y - X : Config 7) ≤ ljEnergy Y := by
  have ht := sum_le_sum (s := unorderedPairs 7) (fun p hp => edge_support hx hy p hp)
  rw [sum_add_distrib,sum_add_distrib,stationary h Y,add_zero] at ht
  exact (add_le_add le_rfl (frame_bound hd)).trans ht

theorem direction_pos (D : Config 7) (hd : D ≠ 0) : 0 < frobSq D := by
  obtain ⟨i,j,h⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! ht
    exact hd (funext fun i => funext fun j => ht i j)
  exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ⟨i,mem_univ _,
    sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero h⟩⟩

theorem aligned_unique {X Y : Config 7} (h : Minimizer X) (k : Minimizer Y)
    (hx : Near X) (hy : Near Y) (hs : X - witness ∈ LinearMap.ker constraints)
    (ht : Y - witness ∈ LinearMap.ker constraints) : X = Y := by
  have hd : Y - X ∈ LinearMap.ker constraints := by
    simpa using (LinearMap.ker constraints).sub_mem ht hs
  by_contra hne
  exact (not_lt_of_ge (k.2 X h.1)) (lt_of_lt_of_le
    (lt_add_of_pos_right _ (direction_pos _ (sub_ne_zero.mpr (Ne.symm hne)))) (growth h hx hy hd))

/-- Positive definiteness of the ambient second Fréchet derivative restricted
to the same linear slice used for orthogonal alignment. -/
theorem lj3d_n7_slice_hessian_positive {X : Config 7} (h : Minimizer X) (hx : Near X)
    (V : Config 7) (hv : V ∈ LinearMap.ker constraints) (hne : V ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (@ljEnergy 7)) X V V := by
  have hp := direction_pos V hne
  have hf : ContDiffAt ℝ 2 (@ljEnergy 7) (line X V 0) := by
    rw [line_zero]; exact smooth_energy h.1
  have hc : ContinuousAt (fun t => frobSq (line X V t - witness : Config 7)) 0 := by
    simp only [frobSq,line,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), Near (line X V t) :=
    hc.eventually_lt continuousAt_const (by simpa only [line_zero,Near] using hx)
  rw [← line_hessian h.1]
  apply second_positive (a := Real.sqrt (frobSq V)) (b := 0)
    (hf.comp 0 (smooth_line X V)) (Real.sqrt_pos.mpr hp).ne'
  filter_upwards [hu] with t ht
  have hm : line X V t - X = t • V := by simp [line]
  have hs := growth h hx ht (hm.symm ▸ (LinearMap.ker constraints).smul_mem t hv)
  have he : frobSq (t • V : Config 7) = t^2 * frobSq V := by
    simp only [frobSq,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
  rw [hm,he] at hs
  simpa only [Function.comp_apply,line_zero,mul_zero,add_zero,mul_pow,Real.sq_sqrt hp.le] using hs

end
end Pure3DLJ7
