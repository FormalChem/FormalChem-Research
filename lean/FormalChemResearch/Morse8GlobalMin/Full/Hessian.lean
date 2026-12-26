module

public import FormalChemResearch.Morse8GlobalMin.Full.Critical

@[expose] public section


/-! Ambient Morse Hessian evaluated on a line. The two scalar functions
are the transverse and longitudinal eigenvalues of a single bond. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
open scoped Topology Matrix.Norms.Frobenius
set_option maxHeartbeats 500000

noncomputable def transverse (r : ℝ) := 6*morseU 3 r*(1-morseU 3 r)/r
noncomputable def longitudinal (r : ℝ) := 18*morseU 3 r*(2*morseU 3 r-1)
noncomputable def curvature (r m z : ℝ) :=
  transverse r*m + (longitudinal r - transverse r)/r^2*z^2

theorem morse_smooth (X : Points 3 8) (hf : CollisionFree X) :
    ContDiffAt (E := Points 3 8) ℝ 2 E X := by
  unfold E morseEnergy energy GeneralSoundnessKernel.pairEnergy
  apply ContDiffAt.sum (E := Points 3 8)
  intro p hp
  have hq : ContDiffAt ℝ 2 (fun Z : Points 3 8 => sqDist Z p.1 p.2) X := by
    have coord (i : Fin 8) (a : Fin 3) : ContDiffAt ℝ 2 (fun Z : Points 3 8 => Z i a) X := by
      let L : Points 3 8 →ₗ[ℝ] ℝ := ⟨⟨fun Z => Z i a,fun _ _ => rfl⟩,fun _ _ => rfl⟩
      exact L.toContinuousLinearMap.contDiff.contDiffAt
    exact ContDiffAt.sum fun a _ => ((coord p.1 a).sub (coord p.2 a)).pow 2
  have hn := (hf _ _ (ne_of_lt (Finset.mem_filter.mp hp).2)).ne'
  have hr := hq.sqrt hn
  have const (a : ℝ) : ContDiffAt ℝ 2 (fun _ : Points 3 8 => a) X := contDiffAt_const
  exact ((((const 3).mul ((const 1).sub hr)).exp.sub (const 1)).pow 2).sub (const 1)

private theorem bond_derivative (X D : Shape) (i j : Fin 8) (hp : 0 < sqDist X i j) :
    HasDerivAt (fun t : ℝ => -6*(gamma (X+t • D) i j * edgeDot (X+t • D) D i j))
      (curvature (morseDistance X i j) (sqDist D i j) (edgeDot X D i j)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => edgeDot (X+t • D) D i j) (sqDist D i j) 0 := by
    unfold edgeDot sqDist
    apply HasDerivAt.fun_sum
    intro a _
    have h (k : Fin 8) := ((hasDerivAt_id (0:ℝ)).mul_const (D k a)).const_add (X k a)
    convert ((h i).sub (h j)).mul_const (D i a-D j a) using 1 <;> first | rfl | (simp;ring)
  have hr := (sq_line X D i j).sqrt (by simpa using hp.ne')
  have hu := ((hr.const_sub 1).const_mul 3).exp
  have hf := (((hu.pow 2).sub hu).div hr (by simpa using (Real.sqrt_pos_of_pos hp).ne'))
  have hg := (hf.mul hd).const_mul (-6)
  simp only [Pi.div_apply,Pi.sub_apply,Pi.pow_apply,zero_smul,add_zero] at hg
  convert hg using 1 <;> try rfl
  unfold curvature longitudinal transverse morseDistance morseU
  have ht := Real.sqrt_pos_of_pos hp
  field_simp
  ring

private theorem second_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (X D : V) (h : ContDiffAt ℝ 2 f X) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (X + t • D) D)
      (iteratedFDeriv ℝ 2 f X (fun _ => D)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => X+t • D) D 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add X
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) X :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (HasFDerivAt.comp_hasDerivAt_of_eq 0 h1.hasFDerivAt hline
    (show X = X + (0:ℝ) • D by simp)).clm_apply (hasDerivAt_const (0:ℝ) D)
  rw [map_zero,add_zero] at hd
  rw [iteratedFDeriv_two_apply]
  exact hd

theorem morse_hessian (X D : Points 3 8) (hf : CollisionFree X) :
    directionalHessian E X D = ∑ p ∈ unorderedPairs 8,
      curvature (morseDistance X p.1 p.2) (sqDist D p.1 p.2) (edgeDot X D p.1 p.2) := by
  have hc : ContinuousAt (fun t : ℝ => X+t • D) 0 := by fun_prop
  have hopen : ∀ᶠ t : ℝ in 𝓝 0, CollisionFree (X+t • D) :=
    hc.eventually (isOpen_collisionFree.eventually_mem (by
      simp only [zero_smul,add_zero]
      exact hf))
  refine (second_line (V := Points 3 8) E X D (morse_smooth X hf)).unique ?_
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.fun_sum (u := unorderedPairs 8) fun p hp =>
    bond_derivative X D p.1 p.2 (hf _ _ (ne_of_lt (Finset.mem_filter.mp hp).2))) ?_
  filter_upwards [hopen] with t ht
  exact (morse_line _ D ht).trans (Finset.mul_sum _ _ _)

theorem bond_displacement (D : Points 3 8) (i j : Fin 8) (hn : i ≠ j) :
    sqDist D i j ≤ 2*frobSq D := by
  let f := fun i => ∑ a, D i a ^ 2
  have h : f i + f j ≤ frobSq D := by
    have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset (Fin 8)))
      (f := f) (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa [hn,f,frobSq] using ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  unfold f
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by nlinarith only [sq_nonneg (D i a+D j a)]

theorem line_geometry (X D : Points 3 8) (t : ℝ) (i j : Fin 8) :
    sqDist (X+t • D) i j = sqDist X i j + 2*t*edgeDot X D i j + t^2*sqDist D i j ∧
    edgeDot (X+t • D) D i j = edgeDot X D i j + t*sqDist D i j := by
  simp only [sqDist,edgeDot,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  constructor <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem bond_distance_change (X D : Points 3 8) {t s : ℝ} (i j : Fin 8)
    (hs : 0 ≤ s) (hd : t^2*sqDist D i j ≤ s^2) :
    |morseDistance (X+t • D) i j - morseDistance X i j| ≤ s := by
  have cauchy : (edgeDot X D i j)^2 ≤ sqDist X i j*sqDist D i j :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hp : 0 ≤ sqDist X i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ morseDistance X i j := Real.sqrt_nonneg _
  have hq : (morseDistance X i j)^2 = sqDist X i j := Real.sq_sqrt hp
  have h : |t*edgeDot X D i j| ≤ morseDistance X i j*s := by
    apply le_of_sq_le_sq _ (mul_nonneg hr hs)
    rw [sq_abs,mul_pow,mul_pow,hq]
    exact (mul_le_mul_of_nonneg_left cauchy (sq_nonneg t)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hd hp)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hq' : (morseDistance (X+t • D) i j)^2 = sqDist (X+t • D) i j :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [(line_geometry X D t i j).1] at hq'
  have hp' : 0 ≤ morseDistance (X+t • D) i j := Real.sqrt_nonneg _
  have hv := mul_le_mul_of_nonneg_left cauchy (sq_nonneg t)
  have hlow : morseDistance X i j - s ≤ morseDistance (X+t • D) i j := by
    rcases le_total (morseDistance X i j) s with hh|hh
    · linarith only [hh,hp']
    let r := Real.sqrt (t^2*sqDist D i j)
    have hm : 0 ≤ sqDist D i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrr : r^2 = t^2*sqDist D i j := Real.sq_sqrt (by positivity)
    have hrs : r ≤ s := le_of_sq_le_sq (hrr.trans_le hd) hs
    have hh' : |t*edgeDot X D i j| ≤ morseDistance X i j*r := by
      apply le_of_sq_le_sq _ (mul_nonneg hr (Real.sqrt_nonneg _))
      rw [sq_abs,mul_pow,mul_pow,hq,hrr,mul_left_comm (sqDist X i j)]
      exact hv
    refine (sub_le_sub_left hrs _).trans (le_of_sq_le_sq ?_ hp')
    nlinarith only [hrr,hq',hq,(abs_le.mp hh').1]
  have hhigh : morseDistance (X+t • D) i j ≤ morseDistance X i j + s := by
    apply le_of_sq_le_sq _ (add_nonneg hr hs)
    nlinarith only [hq',hq,hu,hd]
  exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hhigh]⟩

theorem critical_separated (i j : Fin 8) (hn : i ≠ j) :
    9/10 ≤ morseDistance criticalPoint i j := by
  unfold morseDistance criticalPoint
  rw [model_distance _ _ _ hn]
  have h : ∀ k, (9/10:ℚ)^2 ≤ (orbitBox rootWindow k).lo := by decide +kernel
  exact Real.le_sqrt_of_sq_le (le_trans (by simpa using (Rat.cast_le (K := ℝ)).mpr (h (orbitOf i j)))
    (orbit_bound critical_window _).1)

theorem critical_ball_free (D : Points 3 8) (hD : frobNorm D ≤ 15/512)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : CollisionFree (criticalPoint+t • D) := by
  intro i j hn
  have hf : frobSq D ≤ (15/512:ℝ)^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD 2
    rwa [Real.sq_sqrt (show 0 ≤ frobSq D from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  have hm : 0 ≤ sqDist D i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) hm
  have hd := bond_distance_change criticalPoint D (t := t) (s := 1/20) i j (by norm_num)
    (by linarith only [hb,bond_displacement D i j hn,hf])
  apply Real.sqrt_pos.mp
  change 0 < morseDistance _ _ _
  linarith only [critical_separated _ _ hn,(abs_le.mp hd).1]

theorem critical_smooth (D : Points 3 8) (hD : frobNorm D ≤ 15/512)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ContDiffAt (E := Points 3 8) ℝ 2 E (criticalPoint+t • D) := by
  exact morse_smooth _ (critical_ball_free D hD t ht)

end Morse8
