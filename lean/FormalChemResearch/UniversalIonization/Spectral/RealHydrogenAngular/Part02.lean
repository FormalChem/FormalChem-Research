module

public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenAngular.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
namespace HydrogenAngular
theorem gradient_self (f : Space → ℂ) :
    (gradientPair f f).re = angularEnergy f := by
  unfold gradientPair angularEnergy
  simp_rw [Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_sum]
  rw [integral_complex_ofReal,Complex.ofReal_re]

theorem gradient_energy (a : Label) : angularEnergy (wave a) = spectralWeight a.1 := by
  rw [← gradient_self,gradient_orthogonal,ite_eq_left rfl,Complex.ofReal_re]

section Parseval

variable {u : Sphere → ℂ} {f : Space → ℂ}

def asL2 (u : Sphere → ℂ) (hu : Continuous u) : H :=
  ContinuousMap.toLp 2 surface ℂ ⟨u,hu⟩

theorem asL2_norm (hu : Continuous u) : ‖asL2 u hu‖^2 = mass u := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  unfold asL2
  rw [ContinuousMap.inner_toLp]
  change (∫ s, u s * conj (u s) ∂surface).re = mass u
  simp_rw [Complex.mul_conj, ← Complex.sq_norm]
  rw [integral_complex_ofReal,Complex.ofReal_re]
  rfl

theorem coefficient_eq (a : Label) (hu : Continuous u) :
    coefficient a u = ⟪Y a, asL2 u hu⟫_ℂ := by
  rw [← wave_lift]
  exact (ContinuousMap.inner_toLp surface
    ⟨_,(wave_smooth a).continuous.comp continuous_subtype_val⟩ ⟨_, hu⟩).symm

private theorem norm_product (a : Label) (v : H) :
    (⟪v,Y a⟫_ℂ * ⟪Y a,v⟫_ℂ).re = ‖⟪Y a,v⟫_ℂ‖^2 := by
  rw [← inner_conj_symm v (Y a),mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem parseval (hu : Continuous u) :
    HasSum (fun a => ‖coefficient a u‖^2) (mass u) := by
  let v := asL2 u hu
  have h := (harmonics.hasSum_inner_mul_inner v v).mapL Complex.reCLM
  rw [← asL2_norm hu]
  simp_rw [fun a => coefficient_eq a hu]
  simpa only [Function.comp_def,Complex.reCLM_apply,harmonics,HilbertBasis.coe_mk,norm_product,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re,v] using h

theorem energy_parseval (hf : ContDiff ℝ ∞ f) :
    HasSum (fun a => spectralWeight a.1 * ‖coefficient a (fun s => f s.val)‖^2)
      (angularEnergy f) := by
  let v := lift f hf.continuous
  let w := lift (L f) (L_smooth hf).continuous
  have h := (harmonics.hasSum_inner_mul_inner w v).mapL Complex.reCLM
  have hw (a : Label) : ⟪w,Y a⟫_ℂ = (spectralWeight a.1 : ℂ) * ⟪v,Y a⟫_ℂ := by
    have he := symmetric hf (wave_smooth a)
    rw [wave_lift, eigen, inner_smul_right] at he
    exact he
  have he (a : Label) :
      (⟪w,Y a⟫_ℂ * ⟪Y a,v⟫_ℂ).re =
        spectralWeight a.1 * ‖coefficient a (fun s => f s.val)‖^2 := by
    rw [hw, mul_assoc,Complex.re_ofReal_mul, norm_product,
      coefficient_eq (u := fun s => f s.val) _ (hf.continuous.comp continuous_subtype_val)]
    rfl
  have hv : (⟪w,v⟫_ℂ).re = angularEnergy f := by
    rw [show ⟪w,v⟫_ℂ = gradientPair f f from green_lift hf hf,gradient_self]
  simpa only [Function.comp_def,Complex.reCLM_apply,harmonics,HilbertBasis.coe_mk,he,hv] using h

def below (M : ℕ) : Finset Label := (Finset.range M).sigma fun _ => Finset.univ

@[simp] theorem mem_below (a : Label) (M : ℕ) : a ∈ below M ↔ a.1 < M := by
  simp [below]

@[simp] theorem card_below (M : ℕ) : (below M).card = M^2 := by
  simp [below,Finset.card_sigma,shellCapacity]

theorem spin_capacity (M : ℕ) :
    Fintype.card (↥(below M) × Fin 2) = 2 * M^2 := by
  simp [mul_comm]

theorem weight_mono : Monotone spectralWeight := by
  intro l k h
  unfold spectralWeight
  gcongr

theorem poincare (M : ℕ) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ a : Label, a.1 < M → coefficient a (fun s => f s.val) = 0) :
    spectralWeight M * mass (fun s => f s.val) ≤ angularEnergy f := by
  refine hasSum_le (fun a => ?_)
    ((parseval (u := fun s => f s.val) (hf.continuous.comp continuous_subtype_val)).mul_left _) (energy_parseval hf)
  by_cases h : a.1 < M
  · simp [ho a h]
  exact mul_le_mul_of_nonneg_right (weight_mono (le_of_not_gt h)) (sq_nonneg _)

theorem poincare_attained (M : ℕ) :
    ∃ g : Space → ℂ, ContDiff ℝ ∞ g ∧ mass (fun s => g s.val) = 1 ∧
      (∀ a : Label, a.1 < M → coefficient a (fun s => g s.val) = 0) ∧
      angularEnergy g = spectralWeight M := by
  let b : Label := ⟨M,⟨0,by omega⟩⟩
  refine ⟨wave b,wave_smooth b,?_,?_,gradient_energy b⟩
  · have hu : Continuous (fun s : Sphere => wave b s.val) := (wave_smooth b).continuous.comp
      continuous_subtype_val
    rw [← asL2_norm hu]
    change ‖lift (wave b) (wave_smooth b).continuous‖^2 = 1
    rw [wave_lift,Y_orthonormal.1 b,one_pow]
  · intro a ha
    have h : a ≠ b := fun e => ha.ne (congrArg Sigma.fst e)
    exact (wave_orthonormal a b).trans (ite_eq_right h)

end Parseval

section Projections

variable {u : Sphere → ℂ} {f : Space → ℂ}

def residue (M : ℕ) (u : Sphere → ℂ) (s : Sphere) : ℂ :=
  u s - ∑ a ∈ below M, coefficient a u * wave a s.val

theorem wave_cont (a : Label) : Continuous (fun s : Sphere => wave a s.val) :=
  (wave_smooth a).continuous.comp continuous_subtype_val

theorem residue_cont (M : ℕ) (hu : Continuous u) : Continuous (residue M u) :=
  hu.sub (continuous_finsetSum _ fun a _ => continuous_const.mul (wave_cont a))

theorem coefficient_residue (a : Label) (M : ℕ) (hu : Continuous u) :
    coefficient a (residue M u) = if a.1 < M then 0 else coefficient a u := by
  have hw := wave_cont a
  have hi (b : Label) (_ : b ∈ below M) :
      Integrable (fun s : Sphere => coefficient b u * wave b s.val * conj (wave a s.val)) surface :=
    sphere_int ((continuous_const.mul (wave_cont b)).mul (continuous_star.comp hw))
  unfold residue
  rw [coefficient]
  simp only [sub_mul, Finset.sum_mul]
  rw [integral_sub (sphere_int (f := fun s : Sphere => u s * conj (wave a s.val))
      (hu.mul (continuous_star.comp hw)))
    (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp_rw [mul_assoc, integral_const_mul,wave_orthonormal]
  simp [coefficient,sub_ite]

private theorem sum_split {x y : Label → ℝ} {X Y : ℝ} (M : ℕ)
    (hx : HasSum x X) (hy : HasSum y Y)
    (he : ∀ a, y a = if a.1 < M then 0 else x a) :
    X = (∑ a ∈ below M, x a) + Y := by
  have h : HasSum (x - y) (∑ a ∈ below M, (x-y) a) :=
    hasSum_sum_of_ne_finset_zero fun a ha => by
      simp only [mem_below] at ha
      simp [he,ha]
  rw [← sub_eq_iff_eq_add, (hx.sub hy).unique h]
  exact Finset.sum_congr rfl fun a ha => by simp [he,(mem_below a M).mp ha]

theorem mass_split (M : ℕ) (hu : Continuous u) :
    mass u = (∑ a ∈ below M, ‖coefficient a u‖^2) + mass (residue M u) := by
  refine sum_split M (parseval hu) (parseval (residue_cont M hu)) fun a => ?_
  rw [coefficient_residue _ _ hu]
  split <;> simp

theorem angular_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) :
    (∑ a ∈ below M, spectralWeight a.1 * ‖coefficient a (fun s => f s.val)‖^2) +
      spectralWeight M * mass (residue M (fun s => f s.val)) ≤ angularEnergy f := by
  let u : Sphere → ℂ := fun s => f s.val
  have hu : Continuous u := hf.continuous.comp continuous_subtype_val
  let x (a : Label) := spectralWeight a.1 * ‖coefficient a u‖^2
  let y (a : Label) := if a.1 < M then x a else 0
  have h : HasSum y (∑ a ∈ below M, x a) := by
    have hy : HasSum y (∑ a ∈ below M, y a) := hasSum_sum_of_ne_finset_zero
      fun a ha => ite_eq_right (mt (mem_below a M).mpr ha)
    rwa [Finset.sum_congr rfl (show ∀ a ∈ below M, y a = x a from
      fun a ha => ite_eq_left ((mem_below a M).mp ha))] at hy
  refine hasSum_le (fun a => ?_) (h.add
    ((parseval (residue_cont M hu)).mul_left (spectralWeight M))) (energy_parseval hf)
  change y a + spectralWeight M * ‖coefficient a (residue M u)‖^2 ≤ x a
  rw [coefficient_residue _ _ hu]
  unfold y
  split
  · simp
  · rename_i ha
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (weight_mono (le_of_not_gt ha)) (sq_nonneg _)

end Projections

section Rays

variable {f : Space → ℂ}

def slice (f : Space → ℂ) (r : ℝ) (s : Sphere) := f (r • s.val)
def velocity (f : Space → ℂ) (r : ℝ) (s : Sphere) := fderiv ℝ f (r • s.val) s.val
def amp (a : Label) (f : Space → ℂ) (r : ℝ) := coefficient a (slice f r)
def high (M : ℕ) (f : Space → ℂ) (s : Sphere) (r : ℝ) := residue M (slice f r) s

theorem slice_cont (hf : Continuous f) (r : ℝ) : Continuous (slice f r) :=
  hf.comp (continuous_subtype_val.const_smul r)

theorem velocity_cont (hf : ContDiff ℝ ∞ f) (r : ℝ) : Continuous (velocity f r) :=
  ((hf.continuous_fderiv (by simp)).comp
    (continuous_subtype_val.const_smul r)).clm_apply continuous_subtype_val

theorem amp_smooth (a : Label) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (amp a f) := by
  have h := Angular.smooth_integral isCompact_univ (μ := surface)
    (g := fun s => conj (wave a s.val)) (sphere_int (continuous_star.comp (wave_cont a))).integrableOn
    continuous_subtype_val (hf.comp (contDiff_fst.smul contDiff_snd :
      ContDiff ℝ ∞ (fun z : ℝ × Space => z.1 • z.2)))
  unfold amp coefficient slice
  simpa only [Measure.restrict_univ, smul_eq_mul, Function.comp_def,mul_comm]
    using! h

theorem amp_deriv (a : Label) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (amp a f) (coefficient a (velocity f r)) r := by
  let F : ℝ × Space → ℂ := fun z => f (z.1 • z.2)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_fst.smul contDiff_snd)
  have h := sphere_deriv (w := fun s => conj (wave a s.val)) (continuous_star.comp (wave_cont a)) hF r
  have he (s : Sphere) : Angular.firstPartial F (r,s.val) 1 = velocity f r s := by
    have hd : HasDerivAt (fun t : ℝ => (t,s.val)) (1,0) r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)
    have ht : HasDerivAt (fun t : ℝ => t • s.val) s.val r := by
      simpa using (hasDerivAt_id' r).smul_const s.val
    exact (((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd).unique
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ht))
  simp_rw [he] at h
  unfold amp coefficient slice
  simpa only [F,mul_comm] using h

theorem high_smooth (M : ℕ) (hf : ContDiff ℝ ∞ f) (s : Sphere) :
    ContDiff ℝ ∞ (high M f s) :=
  (hf.comp (contDiff_id.smul contDiff_const)).sub
    (ContDiff.sum fun a _ => (amp_smooth a hf).mul contDiff_const)

theorem high_deriv (M : ℕ) (hf : ContDiff ℝ ∞ f) (s : Sphere) (r : ℝ) :
    HasDerivAt (high M f s) (residue M (velocity f r) s) r := by
  have ht : HasDerivAt (fun t : ℝ => t • s.val) s.val r := by
    simpa using (hasDerivAt_id' r).smul_const s.val
  exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ht).sub
    (HasDerivAt.fun_sum (u := below M) (fun a _ => (amp_deriv a hf r).mul_const (wave a s.val))))

theorem slice_vanish (hc : HasCompactSupport f) :
    ∃ B : ℝ, ∀ r : ℝ, B < ‖r‖ → ∀ s : Sphere, slice f r s = 0 ∧ velocity f r s = 0 := by
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  refine ⟨B,fun r hr s => ?_⟩
  have hx : r • s.val ∉ tsupport f := by
    intro hm
    have hh := hB hm
    simp [norm_smul] at hh
    exact hr.not_ge (by simpa using hh)
  exact ⟨image_eq_zero_of_notMem_tsupport (f := f) hx,by simp [velocity,fderiv_of_notMem_tsupport ℝ hx]⟩

theorem amp_compact (a : Label) (hc : HasCompactSupport f) : HasCompactSupport (amp a f) := by
  obtain ⟨B,hB⟩ := slice_vanish hc
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) B) fun r hr => ?_
  have h : B < ‖r‖ := by simpa using hr
  simp [amp,coefficient,fun s => (hB r h s).1]

theorem high_compact (M : ℕ) (s : Sphere) (hc : HasCompactSupport f) :
    HasCompactSupport (high M f s) := by
  obtain ⟨B,hB⟩ := slice_vanish hc
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) B) fun r hr => ?_
  have h : B < ‖r‖ := by simpa using hr
  simp [high,residue,coefficient,fun s => (hB r h s).1]

def profile (a : Label) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : RadialTestComplex :=
  ⟨fun r => r • amp a f r, contDiff_id.smul (amp_smooth a hf),
    (amp_compact a hc).smul_left (f := id), by simp⟩

def tailProfile (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (s : Sphere) : RadialTestComplex :=
  ⟨fun r => r • high M f s r, contDiff_id.smul (high_smooth M hf s),
    (high_compact M s hc).smul_left (f := id), by simp⟩

theorem profile_eq (a : Label) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (r : ℝ) :
    (profile a hf hc).val r = (r : ℂ) * ∫ s : Sphere, conj (wave a s.val) * f (r • s.val) ∂surface := by
  simp only [profile,Complex.real_smul,amp,coefficient,slice,mul_comm]

theorem decompose (M : ℕ) (f : Space → ℂ) (r : ℝ) (s : Sphere) :
    f (r • s.val) = (∑ a ∈ below M, amp a f r * wave a s.val) + high M f s r := by
  unfold high residue amp slice
  abel

theorem high_orthogonal (M : ℕ) (hf : Continuous f) (r : ℝ) (a : Label) (ha : a.1 < M) :
    (∫ s : Sphere, high M f s r * conj (wave a s.val) ∂surface) = 0 :=
  (coefficient_residue a M (slice_cont hf r)).trans (ite_eq_left ha)

end Rays

section Polar

abbrev dr : Measure ℝ := volume.restrict (Ioi 0)
abbrev product : Measure (Sphere × ℝ) := surface.prod dr

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pull (g : Space → E) (p : Sphere × ℝ) := p.2^2 • g (p.2 • p.1.val)

theorem polar_data (g : Space → E) :
    (Integrable g ↔ Integrable (pull g) product) ∧
    (∫ x, g x) = ∫ p, pull g p ∂product := by
  let F : Sphere × Ioi (0 : ℝ) → E := fun z => g (z.2.val • z.1.val)
  have he : F ∘ homeomorphUnitSphereProd Space = g ∘ Subtype.val := by
    funext x
    exact congrArg g ((homeomorphUnitSphereProd_symm_apply_coe Space
      (homeomorphUnitSphereProd Space x)).symm.trans
      (congrArg Subtype.val ((homeomorphUnitSphereProd Space).symm_apply_apply x)))
  have hm := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hi := hm.integrable_comp_emb (g := F) (Homeomorph.measurableEmbedding _)
  rw [he,← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl,
    IntegrableOn,restrict_compl_singleton] at hi
  have h := hm.integral_comp (Homeomorph.measurableEmbedding _) F
  change (∫ x, (F ∘ homeomorphUnitSphereProd Space) x ∂_) = _ at h
  rw [he,Function.comp_def,integral_subtype_comap (measurableSet_singleton _).compl,
    restrict_compl_singleton] at h
  let j : Sphere × Ioi (0:ℝ) → Sphere × ℝ := Prod.map id Subtype.val
  let μ : Measure (Ioi (0:ℝ)) := Measure.comap Subtype.val volume
  have hj' : MeasurePreserving (Subtype.val : Ioi (0:ℝ) → ℝ) μ dr :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe measurableSet_Ioi volume⟩
  have : SigmaFinite μ := SigmaFinite.of_map μ hj'.measurable.aemeasurable (by
    rw [hj'.map_eq]; infer_instance)
  have hj : MeasurePreserving j (surface.prod μ) product :=
    (MeasurePreserving.id surface).prod hj'
  have hb : MeasurableEmbedding j :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  rw [← hj.integrable_comp_emb (g := pull g) hb,← hj.integral_comp hb (pull g)]
  have hd : Measurable (fun t : Ioi (0:ℝ) => ENNReal.ofReal (t.val^2)) := by fun_prop
  have hd' : Measurable (fun z : Sphere × Ioi (0:ℝ) => Real.toNNReal (z.2.val^2)) := by fun_prop
  rw [show Module.finrank ℝ Space - 1 = 2 by simp [Space],Measure.volumeIoiPow,
    prod_withDensity_right hd] at hi h
  simp only [ENNReal.ofReal] at hi h
  rw [integrable_withDensity_iff_integrable_smul hd'] at hi
  rw [integral_withDensity_eq_integral_smul hd'] at h
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)] at hi h
  exact ⟨hi,h⟩

theorem polar_integral [CompleteSpace E] {g : Space → E} (hg : Integrable g) :
    (∫ x, g x) = ∫ r in Ioi (0:ℝ), r^2 • ∫ s : Sphere, g (r • s.val) ∂surface := by
  rw [(polar_data g).2,integral_prod_symm _ ((polar_data g).1.mp hg)]
  simp only [pull,integral_smul,dr]

theorem polar_integrable [CompleteSpace E] {g : Space → E} (hg : Integrable g) :
    Integrable (fun r : ℝ => r^2 • ∫ s : Sphere, g (r • s.val) ∂surface) dr := by
  simpa only [pull,integral_smul] using ((polar_data g).1.mp hg).integral_prod_right

end Polar

section Forms

-- This expression is definitionally equal to hydrogenFormComplex in the radial module.
def radialForm (l : ℕ) (u : ℝ → ℂ) :=
  ∫ r in Ioi (0:ℝ), ‖deriv u r‖^2 / 2 +
    (l * ((l : ℝ) + 1) / (2 * r^2) - 1/r) * ‖u r‖^2

def rayCost (l : ℕ) (p : ℝ → ℂ) (r : ℝ) :=
  r^2 / 2 * ‖deriv p r‖^2 + (spectralWeight l / 2 - r) * ‖p r‖^2

theorem rayCost_integrable (l : ℕ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) : Integrable (rayCost l p) dr := by
  have hv := hp.continuous
  have hd := hp.continuous_deriv (by simp)
  apply Integrable.integrableOn
  apply Continuous.integrable_of_hasCompactSupport (by unfold rayCost; fun_prop)
  refine HasCompactSupport.intro hc.isCompact fun r hr => ?_
  simp [rayCost,image_eq_zero_of_notMem_tsupport hr,deriv_of_notMem_tsupport hr]

theorem rayCost_form (l : ℕ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) :
    (∫ r, rayCost l p r ∂dr) = radialForm l (fun r => r • p r) := by
  let B := fun r : ℝ => r/2 * ‖p r‖^2
  have hb : ContDiff ℝ 1 B := ((contDiff_id.div_const (2:ℝ)).mul (hp.norm_sq ℂ)).of_le (by simp)
  have hk : HasCompactSupport B := HasCompactSupport.intro hc.isCompact fun r hr => by
    simp [B,image_eq_zero_of_notMem_tsupport hr]
  have h := hk.integral_Ioi_deriv_eq hb 0
  rw [show B 0 = 0 by simp [B],neg_zero] at h
  have hi : Integrable (deriv B) dr :=
    ((hb.continuous_deriv le_rfl).integrable_of_hasCompactSupport hk.deriv).integrableOn
  unfold radialForm
  conv_lhs => rw [← add_zero (∫ r, rayCost l p r ∂dr),← h,← integral_add
    (rayCost_integrable l hp hc) hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hd := (hp.differentiable (by simp) r).hasDerivAt
  have hB : HasDerivAt B (1 / 2 * ‖p r‖^2 + r/2 * (2 * ⟪p r,deriv p r⟫_ℝ)) r :=
    ((hasDerivAt_id' r).div_const 2).mul hd.norm_sq
  have he : HasDerivAt (fun t : ℝ => t • p t) (r • deriv p r + (1:ℝ) • p r) r :=
    (hasDerivAt_id' r).smul hd
  rw [hB.deriv, he.deriv,one_smul,norm_add_sq_real,real_inner_smul_left,real_inner_comm (p r)]
  simp only [rayCost,spectralWeight,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change 0 < r at hr
  field_simp
  ring

def kinetic (f : Space → ℂ) (x : Space) := ∑ i, ‖d i f x‖^2
def potential (f : Space → ℂ) (x : Space) := ‖f x‖^2 / ‖x‖
def form (f : Space → ℂ) := (∫ x, kinetic f x) / 2 - ∫ x, potential f x

variable {f : Space → ℂ}

theorem kinetic_cont (hf : ContDiff ℝ ∞ f) : Continuous (kinetic f) :=
  continuous_finsetSum _ fun i _ => (d_smooth i hf).continuous.norm.pow 2

theorem kinetic_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (kinetic f) := by
  apply (kinetic_cont hf).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro hc.isCompact fun x hx => ?_
  simp [kinetic,d,fderiv_of_notMem_tsupport ℝ hx]

theorem potential_integrable (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (potential f) := by
  rw [(polar_data _).1]
  obtain ⟨B,hB⟩ := slice_vanish hc
  have h : Integrable (fun z : Sphere × ℝ => z.2 * ‖slice f z.2 z.1‖^2) product := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold slice; fun_prop)
    refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall (0:ℝ) B)) ?_
    rintro ⟨s,r⟩ hr
    have hl : B < ‖r‖ := by simpa using hr
    simp [(hB r hl s).1]
  refine h.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := surface)).ae (ae_restrict_mem (μ := volume)
    (measurableSet_Ioi (a := (0:ℝ))))] with z hz
  change 0 < z.2 at hz
  simp [pull,potential,slice,norm_smul,abs_of_pos hz]
  field_simp

private theorem tangent_norm (f : Space → ℂ) (s : Sphere) :
    ∑ i, ‖T i f s.val‖^2 = kinetic f s.val - ‖R f s.val‖^2 := by
  have hs : ∑ i, (s.val i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,unit,one_pow]
  have h (i : I) : ‖T i f s.val‖^2 = ‖d i f s.val‖^2 -
      2 * ⟪s.val i • d i f s.val,R f s.val⟫_ℝ + (s.val i)^2 * ‖R f s.val‖^2 := by
    rw [T,← Complex.real_smul,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_left,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have he : ∑ i, s.val i • d i f s.val = R f s.val := by
    simp only [Complex.real_smul,← R_eq]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← sum_inner,he,
    ← Finset.sum_mul,hs,real_inner_self_eq_norm_sq]
  unfold kinetic
  ring

def stretch (f : Space → ℂ) (r : ℝ) (x : Space) := f (r • x)

theorem stretch_smooth (hf : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (stretch f r) :=
  hf.comp ((contDiff_const (c := r)).smul contDiff_id)

theorem tangent_stretch (hf : ContDiff ℝ ∞ f) (r : ℝ) (s : Sphere) :
    ∑ i, ‖T i (stretch f r) s.val‖^2 =
      r^2 * kinetic f (r • s.val) - r^2 * ‖velocity f r s‖^2 := by
  let A := r • ContinuousLinearMap.id ℝ Space
  have he (v : Space) : fderiv ℝ (stretch f r) s.val v = r • fderiv ℝ f (r • s.val) v := by
    change fderiv ℝ (f ∘ A) s.val v = _
    rw [fderiv_comp _ (hf.differentiable (by simp) _) A.differentiableAt, A.fderiv]
    exact map_smul (fderiv ℝ f (r • s.val)) r v
  rw [tangent_norm]
  simp only [kinetic,d,R,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum,velocity]

theorem kinetic_sphere (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    r^2 * (∫ s : Sphere, kinetic f (r • s.val) ∂surface) =
      angularEnergy (stretch f r) + r^2 * mass (velocity f r) := by
  have hi : Integrable (fun s : Sphere => r^2 * kinetic f (r • s.val)) surface :=
    sphere_int (continuous_const.mul ((kinetic_cont hf).comp (continuous_subtype_val.const_smul r)))
  have hj : Integrable (fun s : Sphere => r^2 * ‖velocity f r s‖^2) surface :=
    sphere_int (continuous_const.mul ((velocity_cont hf r).norm.pow 2))
  unfold angularEnergy mass
  simp_rw [tangent_stretch hf]
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,sub_add_cancel]

end Forms

section Integration

variable {f : Space → ℂ}

theorem high_cont (M : ℕ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun z : Sphere × ℝ => high M f z.1 z.2) := by
  have h := hf.continuous
  change Continuous (fun z : Sphere × ℝ => f (z.2 • z.1.val) -
    ∑ a ∈ below M, amp a f z.2 * wave a z.1.val)
  exact (by fun_prop : Continuous (fun z : Sphere × ℝ => f (z.2 • z.1.val))).sub
    (continuous_finsetSum _ fun a _ =>
      ((amp_smooth a hf).continuous.comp continuous_snd).mul ((wave_cont a).comp continuous_fst))

theorem high_deriv_cont (M : ℕ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun z : Sphere × ℝ => deriv (high M f z.1) z.2) := by
  have he (s : Sphere) (r : ℝ) : deriv (high M f s) r =
      velocity f r s - ∑ a ∈ below M, deriv (amp a f) r * wave a s.val := by
    rw [(high_deriv M hf s r).deriv]
    simp only [residue,fun a => (amp_deriv a hf r).deriv]
  simp_rw [he]
  have h := hf.continuous_fderiv (by simp)
  have hv : Continuous (fun z : Sphere × ℝ => velocity f z.2 z.1) := by
    unfold velocity
    fun_prop
  exact hv.sub (continuous_finsetSum _ fun a _ =>
    (((amp_smooth a hf).continuous_deriv (by simp)).comp continuous_snd).mul
      ((wave_cont a).comp continuous_fst))

theorem high_integrable (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {G : ℝ → ℂ → ℂ → ℝ} (hg : Continuous (fun z : ℝ × ℂ × ℂ => G z.1 z.2.1 z.2.2))
    (hz : ∀ r, G r 0 0 = 0) :
    Integrable (fun z : Sphere × ℝ => G z.2 (high M f z.1 z.2) (deriv (high M f z.1) z.2))
      product := by
  apply Continuous.integrable_of_hasCompactSupport
    (hg.comp (continuous_snd.prodMk ((high_cont M hf).prodMk (high_deriv_cont M hf))))
  obtain ⟨B,hB⟩ := slice_vanish hc
  refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall (0:ℝ) B)) ?_
  rintro ⟨s,r⟩ hr
  have hl : B < ‖r‖ := by simpa using hr
  change G r (high M f s r) (deriv (high M f s) r) = 0
  rw [(high_deriv M hf s r).deriv]
  simp [high,residue,coefficient,fun t => (hB r hl t).1,fun t => (hB r hl t).2,hz]

theorem high_cost_integrable (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z : Sphere × ℝ => rayCost M (high M f z.1) z.2) product :=
  high_integrable M hf hc
    (G := fun r u v => r^2 / 2 * ‖v‖^2 + (spectralWeight M / 2 - r) * ‖u‖^2)
    (by fun_prop) (by simp)

theorem high_mass_integrable (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z : Sphere × ℝ => ‖z.2 • high M f z.1 z.2‖^2) product :=
  high_integrable M hf hc (G := fun r u _ => ‖r • u‖^2) (by fun_prop) (by simp)

theorem high_cost (M : ℕ) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    (∫ s : Sphere, rayCost M (high M f s) r ∂surface) =
      r^2/2 * mass (residue M (velocity f r)) +
      (spectralWeight M / 2 - r) * mass (residue M (slice f r)) := by
  have h₁ := residue_cont M (velocity_cont hf r)
  have h₂ := residue_cont M (slice_cont hf.continuous r)
  unfold rayCost mass
  simp_rw [fun s => (high_deriv M hf s r).deriv, high]
  rw [integral_add (sphere_int (by fun_prop)) (sphere_int (by fun_prop)),
    integral_const_mul,integral_const_mul]

theorem sphere_form_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    (∑ a ∈ below M, rayCost a.1 (amp a f) r) +
      (∫ s : Sphere, rayCost M (high M f s) r ∂surface) ≤
      r^2 * (∫ s : Sphere, kinetic f (r • s.val) ∂surface) / 2 - r * mass (slice f r) := by
  have ha := angular_lower M (stretch_smooth hf r)
  change (∑ a ∈ below M, spectralWeight a.1 * ‖coefficient a (slice f r)‖^2) +
      spectralWeight M * mass (residue M (slice f r)) ≤ angularEnergy (stretch f r) at ha
  rw [kinetic_sphere hf, high_cost M hf, mass_split M (slice_cont hf.continuous r),
    mass_split M (velocity_cont hf r)]
  have he (a : Label) : rayCost a.1 (amp a f) r =
      r^2 / 2 * ‖coefficient a (velocity f r)‖^2 +
      (1/2 * (spectralWeight a.1 * ‖coefficient a (slice f r)‖^2) -
        r * ‖coefficient a (slice f r)‖^2) := by
    rw [rayCost,(amp_deriv a hf r).deriv,amp]
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [ha]

theorem potential_sphere {r : ℝ} (hr : 0 < r) (f : Space → ℂ) :
    r^2 • (∫ s : Sphere, potential f (r • s.val) ∂surface) = r * mass (slice f r) := by
  simp [potential,norm_smul,abs_of_pos hr,integral_div,mass,slice]
  field_simp

theorem form_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∑ a ∈ below M, radialForm a.1 (profile a hf hc).val) +
      (∫ s : Sphere, radialForm M (tailProfile M hf hc s).val ∂surface) ≤ form f := by
  have hi := kinetic_integrable hf hc
  have hj := potential_integrable hf.continuous hc
  have hk := high_cost_integrable M hf hc
  have hl (a : Label) (_ : a ∈ below M) := rayCost_integrable a.1 (amp_smooth a hf) (amp_compact a hc)
  have hL (a : Label) : radialForm a.1 (profile a hf hc).val =
      ∫ r, rayCost a.1 (amp a f) r ∂dr :=
    (rayCost_form _ (amp_smooth a hf) (amp_compact a hc)).symm
  have hH (s : Sphere) : radialForm M (tailProfile M hf hc s).val =
      ∫ r, rayCost M (high M f s) r ∂dr :=
    (rayCost_form _ (high_smooth M hf s) (high_compact M s hc)).symm
  simp_rw [hL,hH]
  rw [← integral_finsetSum _ hl, ← integral_prod _ hk, integral_prod_symm _ hk,
    ← integral_add (integrable_finsetSum _ hl) hk.integral_prod_right, form,
    polar_integral hi,polar_integral hj,← integral_div,
    ← integral_sub ((polar_integrable hi).div_const 2) (polar_integrable hj)]
  refine integral_mono_ae ((integrable_finsetSum _ hl).add hk.integral_prod_right)
    (((polar_integrable hi).div_const 2).sub (polar_integrable hj)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  rw [potential_sphere hr]
  exact sphere_form_lower M hf r

end Integration

section Spatial

variable {f : Space → ℂ} {u v : ℝ → ℂ}

/-- The radial input uses Lebesgue measure dr. The value at the origin is zero. -/
def orbital (a : Label) (u : ℝ → ℂ) (x : Space) :=
  (u ‖x‖ / (‖x‖ : ℂ)) * wave a (‖x‖⁻¹ • x)

theorem orbital_ray (a : Label) (u : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (s : Sphere) :
    orbital a u (r • s.val) = (u r / (r : ℂ)) * wave a s.val := by
  simp [orbital,norm_smul,abs_of_pos hr,inv_smul_smul₀ hr.ne']

theorem orbital_mem (a : Label) (hu : Measurable u)
    (hi : Integrable (fun r => ‖u r‖^2) dr) : MemLp (orbital a u) 2 volume := by
  have hw := (wave_smooth a).continuous
  have hm : Measurable (orbital a u) := by unfold orbital; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, (polar_data _).1]
  refine ((sphere_int ((wave_cont a).norm.pow 2)).mul_prod hi).congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := surface)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with z hz
  change 0 < z.2 at hz
  simp only [pull,orbital_ray a u hz,smul_eq_mul,norm_mul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hz]
  field_simp
  exact mul_comm _ _

theorem orbital_test_mem (a : Label) (p : RadialTestComplex) :
    MemLp (orbital a p.val) 2 volume :=
  orbital_mem a p.property.1.continuous.measurable
    ((p.property.1.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := 2) p.property.2.1).norm.integrable_sq.integrableOn)

theorem orbital_pair (a b : Label) (hu : MemLp (orbital a u) 2 volume)
    (hv : MemLp (orbital b v) 2 volume) :
    (∫ x, conj (orbital a u x) * orbital b v x) =
      if a = b then ∫ r, conj (u r) * v r ∂dr else 0 := by
  have h : Integrable (fun x => conj (orbital a u x) * orbital b v x) :=
    OAI.Coulomb.integrable_star_mul hu hv
  rw [polar_integral h]
  have he (r : ℝ) (hr : 0 < r) :
      r^2 • (∫ s : Sphere, conj (orbital a u (r • s.val)) * orbital b v (r • s.val) ∂surface) =
        (conj (u r) * v r) * (if a = b then 1 else 0) := by
    have hh (s : Sphere) : conj (orbital a u (r • s.val)) * orbital b v (r • s.val) =
        (conj (u r) * v r / (r : ℂ)^2) * (wave b s.val * conj (wave a s.val)) := by
      rw [orbital_ray _ _ hr,orbital_ray _ _ hr,map_mul,map_div₀, Complex.conj_ofReal]
      ring
    simp_rw [hh]
    rw [integral_const_mul,wave_orthonormal,Complex.real_smul,Complex.ofReal_pow]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  refine (setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun {r} hr => he r hr)).trans ?_
  by_cases hab : a = b <;> simp [hab,dr]

theorem orbital_overlap (a : Label) (hu : MemLp (orbital a u) 2 volume)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, conj (orbital a u x) * f x) =
      ∫ r, conj (u r) * (profile a hf hc).val r ∂dr := by
  have h : Integrable (fun x => conj (orbital a u x) * f x) :=
    OAI.Coulomb.integrable_star_mul hu (hf.continuous.memLp_of_hasCompactSupport hc)
  rw [polar_integral h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  simp_rw [orbital_ray _ _ hr,map_mul,map_div₀,Complex.conj_ofReal,mul_assoc]
  rw [integral_const_mul,profile_eq,Complex.real_smul,Complex.ofReal_pow]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

def part (a : Label) (f : Space → ℂ) := orbital a (fun r => r • amp a f r)

def remainder (M : ℕ) (f : Space → ℂ) (x : Space) :=
  f x - ∑ a ∈ below M, part a f x

theorem spatial_decomposition (M : ℕ) (f : Space → ℂ) :
    f = (∑ a ∈ below M, part a f) + remainder M f := by
  funext x
  rw [Pi.add_apply,Finset.sum_apply,remainder]
  abel

theorem part_mem (a : Label) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (part a f) 2 volume := orbital_test_mem a (profile a hf hc)

theorem remainder_mem (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (remainder M f) 2 volume :=
  (hf.continuous.memLp_of_hasCompactSupport hc).sub
    (memLp_finsetSum _ (fun a _ => part_mem a hf hc))

theorem part_ray (a : Label) (f : Space → ℂ) {r : ℝ} (hr : 0 < r) (s : Sphere) :
    part a f (r • s.val) = amp a f r * wave a s.val := by
  rw [part,orbital_ray _ _ hr,Complex.real_smul,mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]

theorem remainder_ray (M : ℕ) (f : Space → ℂ) {r : ℝ} (hr : 0 < r) (s : Sphere) :
    remainder M f (r • s.val) = high M f s r := by
  unfold remainder
  simp_rw [part_ray _ _ hr]
  rfl

theorem part_orthogonal {a b : Label} (hab : a ≠ b) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    (∫ x, conj (part a f x) * part b f x) = 0 :=
  (orbital_pair a b (orbital_test_mem a (profile a hf hc))
    (orbital_test_mem b (profile b hf hc))).trans (ite_eq_right hab)

theorem remainder_orthogonal (M : ℕ) (a : Label) (ha : a.1 < M)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, conj (part a f x) * remainder M f x) = 0 := by
  have h : Integrable (fun x => conj (part a f x) * remainder M f x) :=
    OAI.Coulomb.integrable_star_mul (part_mem a hf hc) (remainder_mem M hf hc)
  rw [polar_integral h]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  change 0 < r at hr
  simp_rw [part_ray _ _ hr,remainder_ray _ _ hr,map_mul,mul_assoc,
    mul_comm (conj (wave a _)) (high M f _ r)]
  rw [integral_const_mul,high_orthogonal M hf.continuous _ _ ha,mul_zero,smul_zero]

end Spatial

section Physical
variable {f : Space → ℂ}

theorem part_mass (a : Label) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖part a f x‖^2) = ∫ r, ‖(profile a hf hc).val r‖^2 ∂dr := by
  have h := orbital_pair a a (orbital_test_mem a (profile a hf hc))
    (orbital_test_mem a (profile a hf hc))
  rw [ite_eq_left rfl] at h
  simp only [Complex.conj_mul',← Complex.ofReal_pow,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem remainder_mass (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖remainder M f x‖^2) =
      ∫ s : Sphere, ∫ r, ‖(tailProfile M hf hc s).val r‖^2 ∂dr ∂surface := by
  rw [(polar_data _).2]
  refine Eq.trans ?_ (integral_prod _ (high_mass_integrable M hf hc))
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := surface)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with z hz
  change 0 < z.2 at hz
  simp only [pull,smul_eq_mul,remainder_ray _ _ hz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem mass_decomposition (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖f x‖^2) =
      (∑ a ∈ below M, ∫ r, ‖(profile a hf hc).val r‖^2 ∂dr) +
      (∫ x, ‖remainder M f x‖^2) := by
  have h (a : Label) (_ : a ∈ below M) :
      Integrable (fun r => ‖(profile a hf hc).val r‖^2) dr :=
    (((profile a hf hc).property.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      (p := 2) (profile a hf hc).property.2.1).norm.integrable_sq).integrableOn
  have hi := (remainder_mem M hf hc).norm.integrable_sq
  have hj := (hf.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).norm.integrable_sq
  rw [polar_integral hj,polar_integral hi,← integral_finsetSum _ h,← integral_add
    (integrable_finsetSum _ h) (polar_integrable hi)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  simp only [remainder_ray M f hr,smul_eq_mul,profile,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ← Finset.mul_sum,← mul_add]
  exact congrArg (r^2 * ·) (mass_split M (slice_cont hf.continuous r))

end Physical
end HydrogenAngular
end
end AtomicIonization.Unconditional
