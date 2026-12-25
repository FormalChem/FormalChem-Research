module

public import FormalChemResearch.UniversalIonization.Operator.Variational.TensorLp
public import FormalChemResearch.UniversalIonization.Screening.ThreeChannelEnergy
public import FormalChemResearch.UniversalIonization.SecondPeriod.SlaterTrials

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 800000

open AtomicIonization.SecondPeriod.SlaterTrials

theorem integral_radial (h : ℝ → ℝ) :
    (∫ x : Space, h ‖x‖) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), h r * r ^ 2 := by
  have e := integral_fun_norm_addHaar (volume : Measure Space) h
  norm_num [Space, Measure.real, smul_eq_mul, ENNReal.toReal_ofReal
    (show 0 ≤ Real.pi * 4 / 3 by positivity)] at e
  rw [e]
  simp_rw [mul_comm (h _) (_ ^ 2)]
  ring

theorem radial_moment (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ r : ℝ in Ioi 0, r ^ n * Real.exp (-a * r)) = n.factorial / a ^ (n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (n : ℝ)+1 by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast] at h
  simpa [neg_mul, div_pow, div_eq_mul_inv, mul_comm] using h

theorem integrable_radial_moment (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-a*r)) (Ioi 0) :=
  Integrable.of_integral_ne_zero ((radial_moment n ha).trans_ne (by positivity))

theorem space_moment (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x : Space, ‖x‖ ^ n * Real.exp (-a * ‖x‖)) =
      4 * Real.pi * (n + 2).factorial / a ^ (n + 3) := by
  rw [integral_radial (fun r => r ^ n * Real.exp (-a*r))]
  simp_rw [mul_right_comm (_ ^ n) (Real.exp _) (_ ^ 2), ← pow_add]
  rw [radial_moment _ ha]
  ring

theorem space_moment_div_norm (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x : Space, ‖x‖ ^ n * Real.exp (-a * ‖x‖) / ‖x‖) =
      4 * Real.pi * (n + 1).factorial / a ^ (n + 2) := by
  rw [integral_radial (fun r => r ^ n * Real.exp (-a*r) / r), mul_div_assoc,
    ← radial_moment (n+1) ha]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [pow_succ r n]
  field_simp

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- On a plane at height z, the area element is 2π t dt in the spatial radius t. -/
private theorem plane_slice (F : ℝ → ℝ) (z : ℝ) :
    (Integrable (fun y : Plane => F (Real.sqrt (z^2 + ‖y‖^2))) ↔
      IntegrableOn (fun t => t * F t) (Ioi |z|)) ∧
    (∫ y : Plane, F (Real.sqrt (z^2 + ‖y‖^2))) =
      2 * Real.pi * ∫ t in Ioi |z|, t * F t := by
  let φ (u : ℝ) := Real.sqrt (z^2 + u^2)
  have hφ : φ '' Ioi 0 = Ioi |z| := by
    ext t
    constructor
    · rintro ⟨u, hu : 0 < u, rfl⟩
      refine Real.lt_sqrt_of_sq_lt (x := |z|) (by rw [sq_abs]; linarith [sq_pos_of_pos hu])
    · intro (ht : |z| < t)
      have h : 0 < t^2 - z^2 := by nlinarith [sq_abs z, abs_nonneg z]
      refine ⟨Real.sqrt (t^2-z^2), Real.sqrt_pos.2 h, ?_⟩
      simp [φ, Real.sq_sqrt h.le, Real.sqrt_sq ((abs_nonneg z).trans ht.le)]
  have hmono : MonotoneOn φ (Ioi 0) := by
    intro u hu v _ huv
    exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (le_of_lt hu) huv 2) _)
  have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt φ (u / φ u) (Ioi 0) u := by
    have hu' : 0 < u := hu
    have h := (((hasDerivAt_id' u).pow 2).const_add (z^2)).sqrt (by dsimp; positivity)
    convert h.hasDerivWithinAt using 1
    simp [φ]
    ring
  have h (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      (u / φ u) • (φ u * F (φ u)) = u * F (φ u) := by
    have hu' : 0 < u := hu
    have hp : 0 < φ u := by unfold φ; positivity
    rw [smul_eq_mul]
    field_simp
  have hi := integrable_fun_norm_addHaar (volume : Measure Plane) (f := fun u => F (φ u))
  have he := integral_fun_norm_addHaar (volume : Measure Plane) (fun u => F (φ u))
  norm_num [Plane, smul_eq_mul, Measure.real, ENNReal.toReal_ofReal Real.pi_pos.le] at hi he
  rw [← hφ, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmono,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmono]
  rw [integrableOn_congr_fun h measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi h]
  exact ⟨hi, by simpa only [φ, mul_assoc] using he⟩

def axisSplit : Space ≃ᵐ ℝ × Plane :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem axisSplit_preserving : MeasurePreserving axisSplit := by
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem axisSplit_norm (p : ℝ × Plane) :
    ‖axisSplit.symm p‖ = Real.sqrt (p.1^2 + ‖p.2‖^2) := by
  have e : axisSplit.symm p = WithLp.toLp 2 (Fin.cons (α := fun _ : Fin 3 => ℝ) p.1
      (WithLp.ofLp p.2)) := by
    simp [axisSplit, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    exact ⟨rfl, rfl⟩
  rw [e, ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 _))]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs]

def strip (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  (Ioi |p.1|).indicator (fun t => t * F p.1 t) p.2

private theorem strip_integral (F : ℝ → ℝ → ℝ) (z : ℝ) :
    (∫ t in Ioi (0 : ℝ), strip F (z,t)) = ∫ t in Ioi |z|, t * F z t := by
  simp only [strip]
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi (abs_nonneg z))]

private theorem axial (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F))
    (hi : Integrable (strip F) (volume.prod (volume.restrict (Ioi 0)))) :
    Integrable (fun y : Space => F (y 0) ‖y‖) ∧
    (∫ y : Space, F (y 0) ‖y‖) =
      2 * Real.pi * ∫ t in Ioi (0 : ℝ), ∫ z : ℝ, strip F (z,t) := by
  let G (p : ℝ × Plane) := F p.1 (Real.sqrt (p.1^2 + ‖p.2‖^2))
  have eg : (fun y : Space => F (y 0) ‖y‖) ∘ axisSplit.symm = G := by
    funext p
    simp only [Function.comp_apply, axisSplit_norm, G]
    have h := congrArg Prod.fst (axisSplit.apply_symm_apply p)
    exact congrArg (fun z => F z (Real.sqrt (p.1^2 + ‖p.2‖^2))) h
  have hg : Integrable G (volume.prod volume) := by
    have hm : Measurable G :=
      hF.comp (show Measurable fun p : ℝ × Plane => (p.1, Real.sqrt (p.1^2 + ‖p.2‖^2))
        by fun_prop)
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hi.prod_right_ae] with z hz
      apply (plane_slice (F z) z).1.mpr
      change IntegrableOn ((Ioi |z|).indicator (fun t => t * F z t)) (Ioi 0) at hz
      rwa [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi (abs_nonneg z))] at hz
    · refine (hi.integral_norm_prod_left.const_mul (2*Real.pi)).congr
        (Eventually.of_forall fun z => ?_)
      dsimp only [G]
      rw [(plane_slice (fun t => ‖F z t‖) z).2]
      congr 1
      rw [← strip_integral (fun z t => ‖F z t‖)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      by_cases hz : |z| < t <;> simp [strip, hz, norm_mul, Real.norm_of_nonneg ht.le]
  have mp := axisSplit_preserving.symm
  constructor
  · exact (mp.integrable_comp_emb axisSplit.symm.measurableEmbedding).mp (eg.symm ▸ hg)
  · rw [← mp.integral_comp', ← integral_prod_symm _ hi]
    change (∫ p, ((fun y : Space => F (y 0) ‖y‖) ∘ axisSplit.symm) p) = _
    rw [eg, Measure.volume_eq_prod, integral_prod _ hg, integral_prod _ hi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [strip_integral]
    exact (plane_slice (F z) z).2

def stripCoulombKernel (r t z : ℝ) : ℝ :=
  (r^2 + t^2 - 2*r*z) ^ (-(1:ℝ)/2)

private theorem angular_integral {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∫ z in Ioo (-t) t, stripCoulombKernel r t z) = 2 * t / max r t := by
  have h := Universal.shell_polar_average hr ht
  have e := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1)
    (stripCoulombKernel r t) t
  rw [smul_eq_mul, mul_neg_one, mul_one, intervalIntegral.integral_of_le (show -t ≤ t by linarith),
    integral_Ioc_eq_integral_Ioo] at e
  rw [← e]
  simp only [stripCoulombKernel, ← mul_assoc]
  linear_combination 2 * t * h

private theorem shellKernel_nonneg {r t z : ℝ} (hr : 0 < r) (hz : z < t) :
    0 ≤ stripCoulombKernel r t z := by
  apply Real.rpow_nonneg
  nlinarith [sq_nonneg (r-t)]

private theorem strip_at (g : ℝ → ℝ) (r t : ℝ) :
    (fun z => strip (fun z t => g t * stripCoulombKernel r t z) (z,t)) =
      (Ioo (-t) t).indicator (fun z => t * (g t * stripCoulombKernel r t z)) := by
  ext z
  simp [strip, indicator, abs_lt]

private theorem strip_shell {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ z, strip (fun z t => g t * stripCoulombKernel r t z) (z,t)) =
      2 * (g t * t^2 / max r t) := by
  rw [strip_at, integral_indicator measurableSet_Ioo, integral_const_mul, integral_const_mul,
    angular_integral hr ht]
  ring

private theorem integrable_strip_shell {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    (hm : Measurable g) (hi : IntegrableOn (fun t => g t * t^2) (Ioi 0)) :
    Integrable (strip (fun z t => g t * stripCoulombKernel r t z))
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hmeas : Measurable (strip (fun z t => g t * stripCoulombKernel r t z)) := by
    exact (show Measurable fun p : ℝ × ℝ => p.2 * (g p.2 * stripCoulombKernel r p.2 p.1)
      by unfold stripCoulombKernel; fun_prop).indicator (measurableSet_lt measurable_fst.abs measurable_snd)
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [strip_at, integrable_indicator_iff measurableSet_Ioo]
    have ht' : 0 < t := ht
    have hk : IntegrableOn (stripCoulombKernel r t) (Ioo (-t) t) :=
      Integrable.of_integral_ne_zero ((angular_integral hr ht').trans_ne (by positivity))
    exact (hk.const_mul _).const_mul _
  · refine (hi.norm.const_mul (2/r)).mono_nonneg
      (hmeas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable) ?_ ?_
    · exact Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have eq : (fun z => ‖strip (fun z t => g t * stripCoulombKernel r t z) (z,t)‖) =
        fun z => strip (fun z t => ‖g t‖ * stripCoulombKernel r t z) (z,t) := by
      funext z
      by_cases hz : |z| < t
      · simp [strip, hz, norm_mul, Real.norm_of_nonneg ht'.le,
          Real.norm_of_nonneg (shellKernel_nonneg hr (abs_lt.mp hz).2)]
      · simp [strip, hz]
    rw [eq, strip_shell hr (fun t => ‖g t‖) ht', norm_mul, Real.norm_of_nonneg (sq_nonneg t)]
    calc
      _ ≤ 2 * (‖g t‖ * t^2 / r) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by ring

/-- Newton's potential of a spherical density. No sign condition is needed. -/
theorem newton_potential (g : ℝ → ℝ) (hm : Measurable g)
    (hi : IntegrableOn (fun t => g t * t^2) (Ioi 0)) (x : Space) (hx : x ≠ 0) :
    Integrable (fun y : Space => g ‖y‖ / ‖x-y‖) ∧
    (∫ y : Space, g ‖y‖ / ‖x-y‖) =
      4 * Real.pi * ∫ t in Ioi (0 : ℝ), g t * t^2 / max ‖x‖ t := by
  let u : Space := EuclideanSpace.single 0 ‖x‖
  let e := (ℝ ∙ (u - x))ᗮ.reflection
  have hu : ‖u‖ = ‖x‖ := by simp [u]
  have he : e u = x := Submodule.reflection_sub hu
  have hpos := norm_pos_iff.mpr hx
  let F := fun z t => g t * stripCoulombKernel ‖x‖ t z
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F stripCoulombKernel
    fun_prop
  obtain ⟨h1,h2⟩ := axial F hF (integrable_strip_shell hpos g hm hi)
  have eq (y : Space) : g ‖e y‖ / ‖x - e y‖ = F (y 0) ‖y‖ := by
    have hn : ‖u-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*‖x‖*y 0 := by
      rw [norm_sub_sq_real, hu]
      simp [u, EuclideanSpace.inner_single_left]
      ring
    rw [e.norm_map, show x - e y = e (u-y) by rw [map_sub, he], e.norm_map]
    unfold F stripCoulombKernel
    rw [← hn, neg_div, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
  constructor
  · apply (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mp
    simpa only [Function.comp_def, eq] using h1
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  simp_rw [eq]
  rw [h2]
  have h : (∫ t in Ioi (0 : ℝ), ∫ z : ℝ, strip F (z,t)) =
      ∫ t in Ioi (0 : ℝ), 2 * (g t * t^2 / max ‖x‖ t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => strip_shell hpos g ht
  rw [h, integral_const_mul]
  ring

theorem newton_shell (f g : ℝ → ℝ) (hm : Measurable g)
    (hi : IntegrableOn (fun t => g t * t^2) (Ioi 0)) :
    (∫ x : Space, ∫ y : Space, f ‖x‖ * g ‖y‖ / ‖x-y‖) =
      (4 * Real.pi)^2 * ∫ r in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        f r * g t / max r t * r^2 * t^2 := by
  calc
    _ = ∫ x : Space, f ‖x‖ * (4 * Real.pi *
        ∫ t in Ioi (0 : ℝ), g t * t^2 / max ‖x‖ t) := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
      simp_rw [mul_div_assoc (f ‖x‖), integral_const_mul, (newton_potential g hm hi x hx).2]
    _ = _ := by
      rw [integral_radial (fun r => f r * (4 * Real.pi *
        ∫ t in Ioi (0 : ℝ), g t * t^2 / max r t)), sq, mul_assoc (4 * Real.pi) (4 * Real.pi)]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)


/-- The radial primitive used also by the orthogonalized 2s orbital. -/
def radialPrimitive (n : ℕ) (a r : ℝ) := r^n * Real.exp (-a*r)

theorem radialPrimitive_mul (i j : ℕ) (a b r : ℝ) :
    radialPrimitive i a r * radialPrimitive j b r = radialPrimitive (i+j) (a+b) r := by
  unfold radialPrimitive
  rw [pow_add, show -(a+b)*r = -a*r + -b*r by ring, Real.exp_add]
  ring

abbrev positiveLine : Measure ℝ := volume.restrict (Ioi 0)

def triangle (i j : ℕ) (a b : ℝ) (p : ℝ × ℝ) :=
  if p.2 < p.1 then radialPrimitive i a p.1 * radialPrimitive j b p.2 else 0

private theorem triangle_integrable (i j : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (triangle i j a b) (positiveLine.prod positiveLine) :=
  ((integrable_radial_moment i ha).mul_prod (integrable_radial_moment j hb)).indicator
    (measurableSet_lt measurable_snd measurable_fst)

private theorem shifted_triangle (i j : ℕ) (a b t : ℝ) (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), triangle i j a b (r,t)) =
      ∫ u in Ioi (0 : ℝ), radialPrimitive i a (t+u) * radialPrimitive j b t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ t,
      ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  by_cases hu : 0 < u
  · simp [indicator, triangle, hu, add_pos ht hu, add_comm u t]
  · simp [indicator, triangle, hu]

private theorem rational_moment (n : ℕ) {a : ℚ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), radialPrimitive n a r) = (moment n a : ℝ) := by
  unfold radialPrimitive moment
  rw [radial_moment _ (show 0 < (a:ℝ) by exact_mod_cast ha)]
  push_cast
  rfl

/-- In the triangle r > t put r = t + u, then expand only (t + u)^i. -/
theorem integral_triangular (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), ∫ r in Ioi t, radialPrimitive i a r * radialPrimitive j b t) =
      (triangular i j a b : ℝ) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hab : 0 < (↑(a+b) : ℝ) := by exact_mod_cast add_pos ha hb
  let T (k : ℕ) (p : ℝ × ℝ) := (i.choose k : ℝ) *
    (radialPrimitive (i-k) a p.1 * radialPrimitive (j+k) (↑(a+b)) p.2)
  have hT (k : ℕ) (_ : k ∈ Finset.range (i+1)) :
      Integrable (T k) (positiveLine.prod positiveLine) :=
    ((integrable_radial_moment (i-k) ha').mul_prod
      (integrable_radial_moment (j+k) hab)).const_mul _
  have ht (u t : ℝ) : radialPrimitive i a (t+u) * radialPrimitive j b t =
      ∑ k ∈ Finset.range (i+1), T k (u,t) := by
    simp only [T, radialPrimitive, add_pow t u, pow_add, Rat.cast_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show -(a:ℝ)*(t+u) = -(a:ℝ)*u + -(a:ℝ)*t by ring, Real.exp_add,
      show -((a:ℝ)+b)*t = -(a:ℝ)*t + -(b:ℝ)*t by ring, Real.exp_add]
    ring
  calc
    _ = ∫ p, ∑ k ∈ Finset.range (i+1), T k p ∂(positiveLine.prod positiveLine) := by
      rw [integral_prod_symm _ (integrable_finsetSum _ hT)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht' : 0 < t) => ?_
      simp_rw [← ht]
      rw [← shifted_triangle _ _ _ _ _ ht']
      change _ = ∫ r in Ioi (0 : ℝ), (Ioi t).indicator
        (fun r => radialPrimitive i a r * radialPrimitive j b t) r
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi ht'.le)]
    _ = _ := by
      rw [integral_finsetSum _ hT, triangular, Rat.cast_list_sum, List.map_map,
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [T, Function.comp_apply]
      rw [integral_const_mul, integral_prod_mul (radialPrimitive (i-k) a)
        (radialPrimitive (j+k) ↑(a+b)), rational_moment _ ha, rational_moment _ (add_pos ha hb)]
      push_cast
      ring

private theorem triangle_eq (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ p, triangle i j a b p ∂(positiveLine.prod positiveLine)) =
      (triangular i j a b : ℝ) := by
  rw [integral_prod_symm _ (triangle_integrable i j (by exact_mod_cast ha) (by exact_mod_cast hb)),
    ← integral_triangular i j ha hb]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  change (∫ r in Ioi (0 : ℝ), (Ioi t).indicator
    (fun r => radialPrimitive i a r * radialPrimitive j b t) r) = _
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi ht.le)]

theorem radial_repulsion (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ r in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
      radialPrimitive i a r * radialPrimitive j b t / max r t * r^2 * t^2) =
      ↑(triangular (i+1) (j+2) a b + triangular (j+1) (i+2) b a) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h1 := triangle_integrable (i+1) (j+2) ha' hb'
  have h2 := (triangle_integrable (j+1) (i+2) hb' ha').swap
  change Integrable (fun p : ℝ × ℝ => triangle (j+1) (i+2) b a p.swap)
    (positiveLine.prod positiveLine) at h2
  rw [Rat.cast_add, ← triangle_eq _ _ ha hb, ← triangle_eq _ _ hb ha,
    ← integral_prod_swap (triangle (j+1) (i+2) b a)]
  refine Eq.trans ?_ ((integral_prod _ (h1.add h2)).symm.trans (integral_add h1 h2))
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne positiveLine r, ae_restrict_mem measurableSet_Ioi] with t hne ht
  have ht' : 0 < t := ht
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [max_eq_left h.le, Pi.add_apply, Prod.swap_prod_mk,
      triangle, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), add_zero, radialPrimitive, pow_add]
    field_simp
  · simp only [max_eq_right h.le, Pi.add_apply, Prod.swap_prod_mk,
      triangle, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), zero_add, radialPrimitive, pow_add]
    field_simp

theorem radialPrimitive_weight (n k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => radialPrimitive n a t * t^k) (Ioi 0) := by
  simp only [radialPrimitive, mul_right_comm (_ ^ n) (Real.exp _), ← pow_add]
  exact integrable_radial_moment _ ha

theorem space_repulsion (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : Space, ∫ y : Space, radialPrimitive i a ‖x‖ * radialPrimitive j b ‖y‖ / ‖x-y‖) =
      (4 * Real.pi)^2 * ↑(triangular (i+1) (j+2) a b + triangular (j+1) (i+2) b a) := by
  rw [newton_shell _ _ (by unfold radialPrimitive; fun_prop)
    (radialPrimitive_weight _ _ (by exact_mod_cast hb)), radial_repulsion i j ha hb]

theorem integrable_space_repulsion (i j : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : Space × Space =>
      radialPrimitive i a ‖p.1‖ * radialPrimitive j b ‖p.2‖ / ‖p.1-p.2‖) := by
  have h (x : Space) := newton_potential (radialPrimitive j b)
    (by unfold radialPrimitive; fun_prop) (radialPrimitive_weight j 2 hb) x
  have hf : Integrable (fun x : Space => radialPrimitive i a ‖x‖ / ‖x‖) :=
    Integrable.of_integral_ne_zero ((space_moment_div_norm i ha).trans_ne (by positivity))
  rw [Measure.volume_eq_prod]
  have hm : Measurable (fun p : Space × Space =>
      radialPrimitive i a ‖p.1‖ * radialPrimitive j b ‖p.2‖ / ‖p.1-p.2‖) := by
    unfold radialPrimitive
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    simp only [mul_div_assoc]
    exact (h x hx).1.const_mul _
  · let C := 4 * Real.pi * ∫ t in Ioi (0 : ℝ), radialPrimitive j b t * t^2
    refine (hf.mul_const C).mono_nonneg
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    have hpos := norm_pos_iff.mpr hx
    have hn (y : Space) : 0 ≤ radialPrimitive i a ‖x‖ * radialPrimitive j b ‖y‖ / ‖x-y‖ := by
      unfold radialPrimitive
      positivity
    simp_rw [Real.norm_of_nonneg (hn _), mul_div_assoc (radialPrimitive i a ‖x‖), integral_const_mul,
      (h x hx).2]
    have hw := radialPrimitive_weight j 2 hb
    have he : (∫ t in Ioi (0 : ℝ), radialPrimitive j b t * t^2 / max ‖x‖ t) ≤
        ∫ t in Ioi (0 : ℝ), radialPrimitive j b t * t^2 / ‖x‖ := by
      have hle : ∀ᵐ t ∂positiveLine, 0 ≤ radialPrimitive j b t * t^2 / max ‖x‖ t ∧
          radialPrimitive j b t * t^2 / max ‖x‖ t ≤ radialPrimitive j b t * t^2 / ‖x‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        unfold radialPrimitive
        exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) hpos (le_max_left _ _)⟩
      exact integral_mono_ae ((hw.div_const _).mono_nonneg (by
        apply Measurable.aestronglyMeasurable
        unfold radialPrimitive
        fun_prop)
        (hle.mono fun _ e => e.1) (hle.mono fun _ e => e.2)) (hw.div_const _) (hle.mono fun _ e => e.2)
    rw [integral_div] at he
    have hnn : 0 ≤ radialPrimitive i a ‖x‖ := by unfold radialPrimitive; positivity
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * Real.pi)) hnn).trans_eq (by
        unfold C
        ring)

def slaterOrbital (k : ℕ) (a : ℝ) (x : Space) : ℂ :=
  ↑(radialPrimitive k a ‖x‖)

def radialSlope (k : ℕ) (a r : ℝ) :=
  (k : ℝ) * radialPrimitive (k-1) a r - a * radialPrimitive k a r

def slaterGradient (k : ℕ) (a : ℝ) (d : Fin 3) (x : Space) : ℂ :=
  ↑(radialSlope k a ‖x‖ * (x d / ‖x‖))

theorem radialPrimitive_deriv (k : ℕ) (a r : ℝ) :
    HasDerivAt (radialPrimitive k a) (radialSlope k a r) r := by
  have h := ((hasDerivAt_id' r).pow k).mul (((hasDerivAt_id' r).const_mul (-a)).exp)
  convert h using 1
  · rfl
  unfold radialSlope radialPrimitive
  simp only [Pi.pow_apply]
  ring

private theorem radialPrimitive_le (k : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ‖radialPrimitive k a r‖ ≤ k.factorial / a^k := by
  unfold radialPrimitive
  rw [Real.norm_of_nonneg (by positivity), neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  have h := Real.pow_div_factorial_le_exp (a*r) (by positivity) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [mul_comm] using h

theorem slater_lipschitz (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C, LipschitzWith C (fun x : Space => radialPrimitive k a ‖x‖) := by
  let C : NNReal := ⟨k * ((k-1).factorial / a^(k-1)) + a * (k.factorial / a^k),
    by positivity⟩
  have h : LipschitzOnWith C (radialPrimitive k a) (Ici 0) := by
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r _ => (radialPrimitive_deriv k a r).hasDerivWithinAt) ?_
    intro r hr
    change ‖radialSlope k a r‖ ≤ (C : ℝ)
    unfold radialSlope
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (radialPrimitive_le _ ha hr) (by positivity))
      (mul_le_mul_of_nonneg_left (radialPrimitive_le _ ha hr) ha.le)
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  exact (h.dist_le_mul _ (norm_nonneg x) _ (norm_nonneg y)).trans
    (mul_le_mul_of_nonneg_left (dist_norm_norm_le x y) (by positivity))

theorem slater_memLp (k : ℕ) {a : ℝ} (ha : 0 < a) : MemLp (slaterOrbital k a) 2 := by
  apply (memLp_two_iff_integrable_sq_norm
    (show AEStronglyMeasurable (slaterOrbital k a) volume by
      unfold slaterOrbital radialPrimitive
      fun_prop)).mpr
  simp only [slaterOrbital, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [sq, radialPrimitive_mul]
  exact Integrable.of_integral_ne_zero ((space_moment (k+k) (add_pos ha ha)).trans_ne
    (by positivity))

theorem slaterGradient_memLp (k : ℕ) {a : ℝ} (ha : 0 < a) (d : Fin 3) :
    MemLp (slaterGradient k a d) 2 := by
  have h := ((slater_memLp (k-1) ha).const_mul (k:ℂ)).sub
    ((slater_memLp k ha).const_mul (a:ℂ))
  refine h.mono (by apply Measurable.aestronglyMeasurable
                    unfold slaterGradient radialSlope radialPrimitive
                    fun_prop) ?_
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
  have hle : ‖x d / ‖x‖‖ ≤ 1 := by
    rw [norm_div, norm_norm, div_le_one (norm_pos_iff.mpr hx)]
    exact PiLp.norm_apply_le x d
  simp only [slaterGradient, radialSlope, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_natCast, slaterOrbital, Pi.sub_apply]
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) hle

theorem slater_lineDeriv (k : ℕ) (a : ℝ) (d : Fin 3) (x : Space) (hx : x ≠ 0) :
    lineDeriv ℝ (fun y : Space => radialPrimitive k a ‖y‖) x (EuclideanSpace.single d 1) =
      radialSlope k a ‖x‖ * (x d / ‖x‖) := by
  let v : Space := EuclideanSpace.single d 1
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hn : HasDerivAt (fun t : ℝ => ‖x + t • v‖) (x d / ‖x‖) 0 := by
    simpa [Real.sqrt_sq, norm_nonneg, mul_div_mul_left, v, EuclideanSpace.inner_single_right]
      using h.norm_sq.sqrt (by simp [hx])
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt
  simpa [Function.comp_def, v] using (radialPrimitive_deriv k a _).comp 0 hn

theorem slater_weakDerivative (k : ℕ) {a : ℝ} (ha : 0 < a) (d : Fin 3) :
    IsWeakDerivative (EuclideanSpace.single d 1) (slaterOrbital k a) (slaterGradient k a d) := by
  intro φ hφ hc
  obtain ⟨_, hL⟩ := slater_lipschitz k ha
  obtain ⟨_, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  have hw := hL.integral_lineDeriv_mul_eq hD hc (EuclideanSpace.single d 1) (μ := volume)
  simp only [lineDeriv_neg, neg_mul, integral_neg] at hw
  simp only [slaterOrbital, slaterGradient, ← Complex.ofReal_mul, integral_complex_ofReal,
    ← Complex.ofReal_neg]
  congr 1
  rw [← neg_eq_iff_eq_neg]
  simp_rw [mul_comm (radialPrimitive k a _) (lineDeriv ℝ φ _ _)]
  rw [← hw]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
  rw [slater_lineDeriv k a d x hx]

end
end AtomicIonization.Unconditional
