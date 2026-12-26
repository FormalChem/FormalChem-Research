module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearConfig

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.RadialIMS
open OAI.CoulombAtom MeasureTheory Filter Slater Occupation Universal
open scoped Topology Real
noncomputable section
set_option maxHeartbeats 250000
attribute [local irreducible] graphComponent graphFormVector fermionGraph

variable {b w : ℝ} {m : ℕ}

def phase (b w r : ℝ) := π / 2 * min (max ((r-b)/w) 0) 1
def angle (b w : ℝ) (y : Space) := phase b w ‖y‖
def chi (b w : ℝ) (y : Space) := Real.cos (angle b w y)
def psi (b w : ℝ) (y : Space) := Real.sin (angle b w y)

theorem partition (b w : ℝ) (y : Space) : chi b w y ^ 2 + psi b w y ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

private theorem angle_range (b w : ℝ) (y : Space) : angle b w y ∈ Set.Icc (0:ℝ) (π/2) := by
  have h : 0 ≤ π / 2 := by positivity
  exact ⟨mul_nonneg h (le_min (le_max_right _ _) zero_le_one),
    mul_le_of_le_one_right h (min_le_right _ _)⟩

theorem chi_range (b w : ℝ) (y : Space) : chi b w y ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := angle_range b w y
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (by positivity)).trans hl,hu⟩,
    Real.cos_le_one _⟩

theorem psi_range (b w : ℝ) (y : Space) : psi b w y ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := angle_range b w y
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hl (hu.trans (by linarith only [Real.pi_pos])),
    Real.sin_le_one _⟩

theorem chi_inner (hw : 0 < w) {y : Space} (hy : ‖y‖ ≤ b) : chi b w y = 1 := by
  simp [chi,angle,phase,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hw.le)]

theorem chi_outer (hw : 0 < w) {y : Space} (hy : b+w ≤ ‖y‖) : chi b w y = 0 := by
  have h : 1 ≤ (‖y‖-b)/w := (one_le_div hw).mpr (by linarith)
  simp [chi,angle,phase,min_eq_right (h.trans (le_max_left _ 0))]

def slope (hw : 0 < w) : NNReal := NNReal.mk (π / (2*w)) (by positivity)

theorem phase_lip (b : ℝ) (hw : 0 < w) : LipschitzWith (slope hw) (phase b w) := by
  have h : LipschitzWith (NNReal.mk (1/w) (by positivity))
      (fun r : ℝ => min (max ((r-b)/w) 0) 1) := by
    refine LipschitzWith.min_const (LipschitzWith.max_const ?_ 0) 1
    apply LipschitzWith.of_dist_le_mul
    intro r s
    rw [Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hw,
      NNReal.coe_mk,one_div,inv_mul_eq_div,Real.dist_eq]
  apply LipschitzWith.of_dist_le_mul
  intro r s
  have he := h.dist_le_mul r s
  rw [Real.dist_eq,NNReal.coe_mk] at he
  rw [Real.dist_eq,phase,phase,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < π/2)]
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ π/2 by positivity)).trans_eq
    (by rw [slope,NNReal.coe_mk]; ring)

theorem angle_lip (b : ℝ) (hw : 0 < w) : LipschitzWith (slope hw) (angle b w) := by
  simpa only [mul_one] using! (phase_lip b hw).comp (lipschitzWith_one_norm (E := Space))

theorem chi_lip (b : ℝ) (hw : 0 < w) : LipschitzWith (slope hw) (chi b w) := by
  simpa only [one_mul] using! Real.lipschitzWith_cos.comp (angle_lip b hw)

theorem psi_lip (b : ℝ) (hw : 0 < w) : LipschitzWith (slope hw) (psi b w) := by
  simpa only [one_mul] using! Real.lipschitzWith_sin.comp (angle_lip b hw)

private theorem norm_coord {y : Space} (hy : y ≠ 0) (a : Fin 3) :
    fderiv ℝ (norm : Space → ℝ) y (spaceDirections a) = y a / ‖y‖ := by
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by simp [hy])).fderiv
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  rw [h]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,
    spaceDirections,EuclideanSpace.inner_single_right]
  simp
  ring

/-- Restrict a radial function to the positive ray through a differentiability point. -/
private theorem profile_diff {c : ℝ → ℝ} {y : Space} (hy : y ≠ 0)
    (hd : DifferentiableAt ℝ (fun z : Space => c ‖z‖) y) :
    DifferentiableAt ℝ c ‖y‖ := by
  let ray := fun r : ℝ => (r / ‖y‖) • y
  have hn := norm_pos_iff.mpr hy
  have he : ray ‖y‖ = y := by simp [ray,hn.ne']
  have hr : DifferentiableAt ℝ ray ‖y‖ := by unfold ray; fun_prop
  rw [← he] at hd
  apply (hd.comp ‖y‖ hr).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hn] with r h
  simp [ray,norm_smul,Real.norm_of_nonneg (div_nonneg h.le hn.le),div_mul_cancel₀ _ hn.ne']

/-- Away from the origin the radial gradient has one unit direction.
At the origin we use the operator norm of the derivative directly. -/
theorem radial_gradient {c : ℝ → ℝ} {L : NNReal} (hc : LipschitzWith L c) (y : Space) :
    (∑ a, fderiv ℝ (c ∘ norm) y (spaceDirections a) ^ 2) ≤ (L:ℝ)^2 := by
  by_cases hy : y = 0
  · subst y
    have hl : LipschitzWith L (c ∘ (norm : Space → ℝ)) := by
      simpa only [mul_one] using! hc.comp (lipschitzWith_one_norm (E := Space))
    exact (SublinearCoulomb.grad_sq _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hl) 2)
  by_cases hd : DifferentiableAt ℝ (c ∘ norm) y
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  have hn : DifferentiableAt ℝ (norm : Space → ℝ) y := differentiableAt_id.norm ℝ hy
  have hr := profile_diff hy hd
  have he := hr.hasDerivAt.comp_hasFDerivAt y hn.hasFDerivAt
  have hcoord (a : Fin 3) :
      fderiv ℝ (c ∘ norm) y (spaceDirections a) =
        deriv c ‖y‖ * (y a / ‖y‖) := by
    rw [he.fderiv,smul_apply,smul_eq_mul,norm_coord hy]
  have hunit : ∑ a, (y a / ‖y‖)^2 = 1 := by
    simp only [div_pow,← Finset.sum_div,← EuclideanSpace.real_norm_sq_eq]
    exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  simp only [hcoord,mul_pow,← Finset.mul_sum,hunit,mul_one]
  simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
    (norm_deriv_le_of_lipschitz (x₀ := ‖y‖) hc) 2

theorem radial_gradient_ae {c : ℝ → ℝ} {L : NNReal} (hc : LipschitzWith L c) :
    ∀ᵐ y : Space, (∑ a, lineDeriv ℝ (c ∘ norm) y (spaceDirections a) ^ 2) ≤ (L:ℝ)^2 := by
  filter_upwards [(hc.comp (lipschitzWith_one_norm (E := Space))).ae_differentiableAt
    (μ := volume)] with y hd
  simp only [hd.lineDeriv_eq_fderiv]
  exact radial_gradient hc y

private theorem rotation_identity (u d : ℝ) (g f : ℂ) :
    ‖(Real.cos u : ℂ) * g + ((-Real.sin u * d : ℝ) : ℂ) * f‖^2 +
    ‖(Real.sin u : ℂ) * g + ((Real.cos u * d : ℝ) : ℂ) * f‖^2 =
    ‖g‖^2 + d^2 * ‖f‖^2 := by
  calc
    _ = (Real.cos u ^ 2 + Real.sin u ^ 2) * (‖g‖^2 + d^2 * ‖f‖^2) := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq,one_mul]

variable (F : fermionGraph (m+1))

def term (p : Space → ℝ) (i : Fin (m+1)) (s : Spins (m+1)) (a : Fin 3)
    (x : Configuration (m+1)) :=
  ‖localField i p (fun y => lineDeriv ℝ p y (spaceDirections a))
    (fun σ => (graphFormVector F).gradient σ i a) (graphFormVector F).value s x‖^2

private theorem term_int {p : Space → ℝ} {L : NNReal} (hp : LipschitzWith L p)
    (hb : ∀ y, ‖p y‖ ≤ 1) (i : Fin (m+1)) (s : Spins (m+1)) (a : Fin 3) :
    Integrable (term F p i s a) := by
  have hs := graphFormVector_sobolev F
  have h₁ := bounded_factor (hs.2.1 s i a)
    (hp.continuous.measurable.comp (measurable_pi_apply i)) (fun x => hb (x i))
  have h₂ := bounded_factor (hs.1 s)
    ((measurable_lineDeriv (v := spaceDirections a) hp.continuous).comp (measurable_pi_apply i))
    (fun _ => norm_lineDeriv_le_of_lipschitz ℝ hp)
  exact (h₁.add h₂).norm.integrable_sq

private theorem term_identity (i : Fin (m+1)) (s : Spins (m+1)) (a : Fin 3)
    (x : Configuration (m+1)) (hd : DifferentiableAt ℝ (angle b w) (x i)) :
    term F (chi b w) i s a x + term F (psi b w) i s a x =
    ‖(graphFormVector F).gradient s i a x‖^2 +
      lineDeriv ℝ (angle b w) (x i) (spaceDirections a) ^ 2 * ‖(graphFormVector F).value s x‖^2 := by
  have hc : lineDeriv ℝ (chi b w) (x i) (spaceDirections a) =
      -Real.sin (angle b w (x i)) * lineDeriv ℝ (angle b w) (x i) (spaceDirections a) := by
    unfold chi
    rw [hd.cos.lineDeriv_eq_fderiv,fderiv_cos hd,smul_apply,smul_eq_mul,hd.lineDeriv_eq_fderiv]
  have hs : lineDeriv ℝ (psi b w) (x i) (spaceDirections a) =
      Real.cos (angle b w (x i)) * lineDeriv ℝ (angle b w) (x i) (spaceDirections a) := by
    unfold psi
    rw [hd.sin.lineDeriv_eq_fderiv,fderiv_sin hd,smul_apply,smul_eq_mul,hd.lineDeriv_eq_fderiv]
  simp only [term,localField,hc,hs]
  exact rotation_identity (angle b w (x i)) (lineDeriv ℝ (angle b w) (x i) (spaceDirections a))
    ((graphFormVector F).gradient s i a x) ((graphFormVector F).value s x)

private theorem sector_bound (b : ℝ) (hw : 0 < w) (i : Fin (m+1)) (s : Spins (m+1)) :
    (∑ a, ∫ x, term F (chi b w) i s a x) + (∑ a, ∫ x, term F (psi b w) i s a x) ≤
    (∑ a, ∫ x, ‖(graphFormVector F).gradient s i a x‖^2) +
      (slope hw : ℝ)^2 * ∫ x, ‖(graphFormVector F).value s x‖^2 := by
  have hc := term_int F (chi_lip b hw)
    (fun y => (Real.norm_of_nonneg (chi_range b w y).1).trans_le (chi_range b w y).2) i s
  have hs := term_int F (psi_lip b hw)
    (fun y => (Real.norm_of_nonneg (psi_range b w y).1).trans_le (psi_range b w y).2) i s
  have hv := graphFormVector_sobolev F
  have hg (a) := (hv.2.1 s i a).norm.integrable_sq
  have hf := (hv.1 s).norm.integrable_sq.const_mul ((slope hw : ℝ)^2)
  rw [← integral_finsetSum _ (fun a _ => hc a),← integral_finsetSum _ (fun a _ => hs a),
    ← integral_finsetSum _ (fun a _ => hg a),← integral_const_mul,
    ← integral_add (integrable_finsetSum _ (fun a _ => hc a)) (integrable_finsetSum _ (fun a _ => hs a)),
    ← integral_add (integrable_finsetSum _ (fun a _ => hg a)) hf]
  refine integral_mono_ae
    ((integrable_finsetSum _ (fun a _ => hc a)).add (integrable_finsetSum _ (fun a _ => hs a)))
    ((integrable_finsetSum _ (fun a _ => hg a)).add hf) ?_
  have he := Measure.quasiMeasurePreserving_eval (fun _ : Fin (m+1) => (volume : Measure Space)) i
  filter_upwards [he.ae ((angle_lip b hw).ae_differentiableAt (μ := volume)),
    he.ae (radial_gradient_ae (phase_lip b hw))] with x hd hgrad
  rw [← Finset.sum_add_distrib]
  simp only [term_identity F i s _ x hd,Finset.sum_add_distrib,
    ← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hgrad (sq_nonneg _))

private theorem kinetic_sum (p : Space → ℝ) :
    localKinetic F p = (∑ i, ∑ s, ∑ a, ∫ x, term F p i s a x) / 2 := by
  unfold localKinetic term
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem pair_bound (hm : formMass (graphFormVector F) = 1) (b : ℝ) (hw : 0 < w) :
    localKinetic F (chi b w) + localKinetic F (psi b w) ≤
      formKinetic (graphFormVector F) + π^2 * ((m+1:ℕ):ℝ) / (8*w^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun s _ => sector_bound F b hw i s
  unfold formMass at hm
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hm,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [kinetic_sum,kinetic_sum,← add_div]
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [formKinetic,Finset.sum_comm (f := fun i s =>
    ∑ a, ∫ x, ‖(graphFormVector F).gradient s i a x‖^2),slope,NNReal.coe_mk]
  ring

theorem kinetic_bound (hm : formMass (graphFormVector F) = 1) (b : ℝ) (hw : 0 < w) :
    localKinetic F (chi b w) ≤ formKinetic (graphFormVector F) +
      π^2 * ((m+1:ℕ):ℝ) / (8*w^2) := by
  have h : 0 ≤ localKinetic F (psi b w) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  exact (le_add_of_nonneg_right h).trans (pair_bound F hm b hw)

/-- Integrability hypotheses shared by the retained and augmented trial densities. -/
structure TrialDensity (ρ : Position → ℝ) : Prop where
  pos : ∀ y, 0 ≤ ρ y
  int : Integrable ρ
  nuc : Integrable (fun y => ρ y / ‖y‖)

variable {ρ : Position → ℝ}

theorem TrialDensity.attraction (h : TrialDensity ρ) :
    Integrable (fun y => 1 / ‖y‖) (fromDensity ρ) := by
  rw [fromDensity_int h.int h.pos]
  simpa only [mul_one_div] using h.nuc

theorem TrialDensity.inner (h : TrialDensity ρ) (r : ℝ)
    (he : ∀ y, ‖y‖ ≤ r → ρ y = graphDensity F y) :
    cumulative (fromDensity ρ) r = massAt F r := by
  rw [massAt_eq,← graphDensity_marginal F,cumulative_indicator,cumulative_indicator,
    fromDensity_integral h.int h.pos,fromDensity_integral (graphDensity_integrable F)
      (graphDensity_nonneg F)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    by_cases hy : ‖y‖ ≤ r <;> simp [hy,he])

theorem TrialDensity.outer (h : TrialDensity ρ) (r : ℝ)
    (he : ∀ y, r < ‖y‖ → ρ y = 0) :
    cumulative (fromDensity ρ) r = ∫ y, ρ y := by
  rw [cumulative_indicator,fromDensity_integral h.int h.pos]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only
  split
  · exact mul_one _
  next hy => rw [mul_zero,he _ (lt_of_not_ge hy)]

theorem cumulative_mono (μ : Measure Position) [IsFiniteMeasure μ] : Monotone (cumulative μ) := by
  intro a b hab
  simp only [cumulative,setIntegral_const,smul_eq_mul,mul_one]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hab)

theorem mass_mono {N : ℕ} (G : fermionGraph N) : Monotone (massAt G) := by
  rw [funext (massAt_eq G)]
  exact cumulative_mono _

def retained (b w : ℝ) (y : Space) := chi b w y ^ 2 * graphDensity F y

theorem retained_nonneg (b w : ℝ) (y : Space) : 0 ≤ retained F b w y :=
  mul_nonneg (sq_nonneg _) (graphDensity_nonneg F _)

theorem retained_le (b w : ℝ) (y : Space) : retained F b w y ≤ graphDensity F y :=
  mul_le_of_le_one_left (graphDensity_nonneg F y)
    (pow_le_one₀ (chi_range b w y).1 (chi_range b w y).2)

theorem retained_valid (b : ℝ) (hw : 0 < w) : TrialDensity (retained F b w) := by
  have hi := graphDensity_integrable F
  have hr : Integrable (retained F b w) := hi.mono_nonneg
    (((chi_lip b hw).continuous.measurable.pow_const 2).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ (retained_nonneg F b w)) (ae_of_all _ (retained_le F b w))
  have ha := (marginal_attraction F).1
  rw [← graphDensity_marginal F,fromDensity_int hi (graphDensity_nonneg F)] at ha
  simp only [mul_one_div] at ha
  refine ⟨retained_nonneg F b w,hr,ha.mono_nonneg ?_
    (ae_of_all _ fun y => div_nonneg (retained_nonneg F b w y) (norm_nonneg _))
    (ae_of_all _ fun y => div_le_div_of_nonneg_right (retained_le F b w y) (norm_nonneg _))⟩
  simp only [div_eq_mul_inv]
  exact hr.aestronglyMeasurable.mul
    (show Measurable (fun y : Space => ‖y‖⁻¹) by fun_prop).aestronglyMeasurable

theorem retained_inner (hw : 0 < w) {y : Space} (hy : ‖y‖ ≤ b) :
    retained F b w y = graphDensity F y := by
  rw [retained,chi_inner hw hy,one_pow,one_mul]

theorem retained_outer (hw : 0 < w) {y : Space} (hy : b+w ≤ ‖y‖) :
    retained F b w y = 0 := by
  rw [retained,chi_outer hw hy,zero_pow (by decide),zero_mul]

theorem trace_bounds (b : ℝ) (hw : 0 < w) :
    massAt F b ≤ (∫ y, retained F b w y) ∧
    (∫ y, retained F b w y) ≤ massAt F (b+w) := by
  have hr := retained_valid F b hw
  have := fromDensity_finite hr.int hr.pos
  have hc := cumulative_mono (fromDensity (retained F b w)) (show b ≤ b+w by linarith)
  rw [hr.inner F b (fun _ => retained_inner F hw),
    hr.outer (b+w) (fun _ h => retained_outer F hw h.le)] at hc
  refine ⟨hc,?_⟩
  rw [massAt_eq,← graphDensity_marginal F,cumulative_indicator,
    fromDensity_integral (graphDensity_integrable F) (graphDensity_nonneg F)]
  refine integral_mono_of_nonneg (ae_of_all _ (retained_nonneg F b w)) ?_ ?_
  · rw [← fromDensity_int (graphDensity_integrable F) (graphDensity_nonneg F),
      graphDensity_marginal]
    exact (integrable_const (μ := marginal F) (1:ℝ)).indicator
      (measurableSet_le measurable_norm measurable_const)
  refine ae_of_all _ fun y => ?_
  simp only
  split
  · rw [mul_one]; exact retained_le _ _ _ _
  next h => rw [retained_outer F hw (lt_of_not_ge h).le,mul_zero]

theorem trace_continuous (hw : 0 < w) : Continuous (fun b => ∫ y, retained F b w y) := by
  refine continuous_of_dominated (F := fun b => retained F b w)
    (fun b => (retained_valid F b hw).int.aestronglyMeasurable)
    (fun b => ae_of_all _ fun y => (Real.norm_of_nonneg (retained_nonneg F b w y)).trans_le
      (retained_le F b w y)) (graphDensity_integrable F) ?_
  refine ae_of_all _ fun y => ?_
  unfold retained chi angle phase
  fun_prop

end
end AtomicIonization.Unconditional.Screening.RadialIMS
