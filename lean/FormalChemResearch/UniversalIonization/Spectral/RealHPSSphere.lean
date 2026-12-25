module

public import FormalChemResearch.UniversalIonization.Screening.VariationalBridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-! Uniform shells about arbitrary centres. The Legendre projection is proved
also at equality of the two radii, where the generating series is singular. -/

namespace AtomicIonization.Unconditional

open AtomicIonization.Universal MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology

noncomputable section

def hpsSphere (c : Position) (R : ℝ) : Measure Position :=
  sphereLaw.map (fun x => c + R • x)

instance hpsSphere_probability (c : Position) (R : ℝ) : IsProbabilityMeasure (hpsSphere c R) :=
  (Measure.isProbabilityMeasure_map_iff (μ := sphereLaw)
    (f := fun x => c + R • x) (by fun_prop)).mpr inferInstance

theorem hpsSphere_ae_ne (c z : Position) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ y ∂hpsSphere c R, y ≠ z := by
  rw [hpsSphere, ae_map_iff (p := fun y => y ≠ z) (by fun_prop)
    (measurableSet_singleton z).compl]
  have h : ∀ᵐ x ∂sphereLaw, x ≠ R⁻¹ • (z - c) := by
    simpa [ae_iff] using sphereLaw_singleton_zero (R⁻¹ • (z - c))
  filter_upwards [h] with x hx he
  apply hx
  rw [← he, add_sub_cancel_left, inv_smul_smul₀ hR.ne']

theorem hpsSphere_integrable {f : Position → ℝ} (hf : Continuous f) (c : Position) (R : ℝ) :
    Integrable f (hpsSphere c R) := by
  rw [hpsSphere, integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
  have hc := hf.comp (show Continuous (fun x : Position => c + R • x) by fun_prop)
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Position) 1).exists_bound_of_continuousOn hc.continuousOn
  refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
  filter_upwards [sphereLaw_unit] with x hx
  exact hM x (by simpa [Metric.mem_sphere] using hx)

private theorem inner_unit_bound {v x : Position} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) :
    |⟪v,x⟫_ℝ| ≤ 1 := by simpa [hv,hx] using abs_real_inner_le_norm v x

private theorem legendre_orthogonal {l n : ℕ} (hn : n ≠ l) {v w : Position}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∫ x, legendre l ⟪v,x⟫_ℝ * legendre n ⟪w,x⟫_ℝ ∂sphereLaw = 0 := by
  let e : Position := PiLp.single 2 2 1
  let U := (ℝ ∙ (e-v))ᗮ.reflection
  have he : ‖e‖ = ‖v‖ := by simp [e,hv]
  have hu : U e = v := Submodule.reflection_sub he
  have hc : Continuous (fun x => legendre l ⟪v,x⟫_ℝ * legendre n ⟪w,x⟫_ℝ) :=
    ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).mul
      ((legendrePoly n).continuous.comp (continuous_const.inner continuous_id))
  rw [← sphereLaw_isometry U, integral_map U.continuous.measurable.aemeasurable
    hc.aestronglyMeasurable]
  have heq (x : Position) : ⟪v,U x⟫_ℝ = x 2 := by
    rw [← hu, U.inner_map_map]
    simp [e, EuclideanSpace.inner_single_left]
  have hwq (x : Position) : ⟪w,U x⟫_ℝ = ⟪U.symm w,x⟫_ℝ := by
    rw [← U.inner_map_map (U.symm w), U.apply_symm_apply]
  simp_rw [heq,hwq]
  exact sphereLaw_legendre_orthog_ne (Ne.symm hn) (by simpa using hw)

def shellKernel (q : ℝ) (w x : Position) : ℝ := 1 / ‖q • w - x‖

private theorem shell_projection_lt {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (l : ℕ) {v w : Position} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∫ x, legendre l ⟪v,x⟫_ℝ * shellKernel q w x ∂sphereLaw =
      q^l * (1 / (2 * (l : ℝ) + 1) * legendre l ⟪v,w⟫_ℝ) := by
  let term (n : ℕ) (x : Position) :=
    q^n * (legendre l ⟪v,x⟫_ℝ * legendre n ⟪w,x⟫_ℝ)
  have hs : HasSum (fun n => ∫ x, term n x ∂sphereLaw)
      (∫ x, legendre l ⟪v,x⟫_ℝ * shellKernel q w x ∂sphereLaw) := by
    apply hasSum_integral_of_dominated_convergence (bound := fun n _ => q^n)
    · intro n
      exact (continuous_const.mul
        (((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).mul
        ((legendrePoly n).continuous.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable
    · intro n
      filter_upwards [sphereLaw_unit] with x hx
      dsimp [term]
      rw [abs_mul,abs_of_nonneg (pow_nonneg hq n),abs_mul]
      exact mul_le_of_le_one_right (pow_nonneg hq n)
        ((mul_le_of_le_one_left (abs_nonneg _) (abs_legendre_le_one l
          (inner_unit_bound hv hx))).trans (abs_legendre_le_one n (inner_unit_bound hw hx)))
    · exact ae_of_all _ fun _ => summable_geometric_of_lt_one hq hq1
    · exact integrable_const _
    · filter_upwards [sphereLaw_unit] with x hx
      have he : ‖q • w - x‖ = Real.sqrt (1 - 2*q*⟪w,x⟫_ℝ + q^2) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hq,hw,hx,real_inner_smul_left]
        congr 1
        ring
      rw [shellKernel,he]
      convert (hasSum_legendre_generating (by rwa [abs_of_nonneg hq] : |q| < 1)
        (inner_unit_bound hw hx)).mul_left (legendre l ⟪v,x⟫_ℝ) using 1
      funext n
      dsimp [term]
      ring
  apply hs.unique
  convert hasSum_ite_eq l (q^l * (1 / (2 * (l : ℝ) + 1) * legendre l ⟪v,w⟫_ℝ)) using 1
  funext n
  unfold term
  rw [integral_const_mul]
  split_ifs with h
  · subst n
    rw [sphereLaw_legendre_reproducing l hv hw]
  · rw [legendre_orthogonal h hv hw,mul_zero]

private theorem shellKernel_tendsto (w : Position) :
    ∀ᵐ x ∂sphereLaw, Tendsto (fun q => shellKernel q w x) (𝓝[<] 1)
      (𝓝 (shellKernel 1 w x)) := by
  have h : ∀ᵐ x ∂sphereLaw, x ≠ w := by simpa [ae_iff] using sphereLaw_singleton_zero w
  filter_upwards [h] with x hx
  have hc : ContinuousAt (fun q : ℝ => 1 / ‖q • w - x‖) 1 :=
    continuousAt_const.div (g := fun q : ℝ => ‖q • w - x‖) (by fun_prop)
      (by simpa [sub_eq_zero] using Ne.symm hx)
  exact hc.continuousWithinAt

private theorem shellKernel_int_lt {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {w : Position} (hw : ‖w‖ = 1) :
    ∫ x, shellKernel q w x ∂sphereLaw = 1 := by
  simpa [legendre_zero] using shell_projection_lt hq hq1 0 hw hw

-- At q = 1 Fatou bounds the limiting integral by the degree-zero projection.
-- This gives an integrable majorant for the signed projections below.
private theorem shellKernel_integrable {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    {w : Position} (hw : ‖w‖ = 1) : Integrable (shellKernel q w) sphereLaw := by
  have hi (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) : Integrable (shellKernel a w) sphereLaw := by
    by_contra h
    have he := shellKernel_int_lt ha ha1 hw
    rw [integral_undef h] at he
    norm_num at he
  rcases hq1.eq_or_lt with he | hl
  · subst q
    let F (a : ℝ) (x : Position) := ENNReal.ofReal (shellKernel a w x)
    have hn (a : ℝ) : ∀ᵐ x ∂sphereLaw, 0 ≤ shellKernel a w x :=
      ae_of_all _ fun x => by unfold shellKernel; positivity
    apply (lintegral_ofReal_ne_top_iff_integrable (by
      apply Measurable.aestronglyMeasurable
      unfold shellKernel
      fun_prop) (hn 1)).mp
    have hem : Tendsto (fun a => ∫⁻ x, F a x ∂sphereLaw) (𝓝[<] 1) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds] with a ha ha0
      dsimp [F]
      rw [← ofReal_integral_eq_lintegral_ofReal (hi a ha0.le ha) (hn a),
        shellKernel_int_lt ha0.le ha hw, ENNReal.ofReal_one]
    have hfat := lintegral_liminf_le (μ := sphereLaw) (u := 𝓝[<] 1) (f := F)
      (by intro a; unfold F shellKernel; fun_prop)
    rw [hem.liminf_eq] at hfat
    have he : ∀ᵐ x ∂sphereLaw, F 1 x = liminf (fun a => F a x) (𝓝[<] 1) := by
      filter_upwards [shellKernel_tendsto w] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae he]
    exact (lt_of_le_of_lt hfat ENNReal.one_lt_top).ne
  · exact hi q hq hl

-- For q > 1/2 the kernels are dominated by twice the limiting kernel off the pole.
private theorem shell_projection {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (l : ℕ) {v w : Position} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∫ x, legendre l ⟪v,x⟫_ℝ * shellKernel q w x ∂sphereLaw =
      q^l * (1 / (2 * (l : ℝ) + 1) * legendre l ⟪v,w⟫_ℝ) := by
  rcases hq1.lt_or_eq with hl | he
  · exact shell_projection_lt hq hl l hv hw
  subst q
  let F (a : ℝ) (x : Position) := legendre l ⟪v,x⟫_ℝ * shellKernel a w x
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, 1/2 < a ∧ a < 1 :=
    ((eventually_gt_nhds (by norm_num : (1:ℝ)/2 < 1)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  have ht : Tendsto (fun a => ∫ x, F a x ∂sphereLaw) (𝓝[<] 1)
      (𝓝 (∫ x, F 1 x ∂sphereLaw)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * shellKernel 1 w x)
    · exact Eventually.of_forall fun a =>
        (((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).measurable.mul
          (show Measurable (shellKernel a w) by unfold shellKernel; fun_prop)).aestronglyMeasurable
    · filter_upwards [hev] with a ha
      have ha0 : 0 ≤ a := by linarith [ha.1]
      have hne : ∀ᵐ x ∂sphereLaw, x ≠ w := by simpa [ae_iff] using sphereLaw_singleton_zero w
      filter_upwards [sphereLaw_unit,hne] with x hx hne
      have hd : 0 < ‖w-x‖ := norm_sub_pos_iff.mpr hne.symm
      have hb : ‖w - x‖ ≤ 2 * ‖a • w - x‖ := by
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        rw [mul_pow,norm_sub_sq_real,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg ha0,
          hw,hx,real_inner_smul_left]
        nlinarith only [sq_nonneg (1-a), mul_nonneg (by linarith [ha.1] : 0 ≤ 4*a-1)
          (sub_nonneg.mpr (abs_le.mp (inner_unit_bound hw hx)).2)]
      have hd' : 0 < ‖a • w - x‖ := by linarith
      unfold F shellKernel
      rw [one_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 1 / ‖a • w - x‖)]
      refine (mul_le_of_le_one_left (by positivity) (abs_legendre_le_one l
        (inner_unit_bound hv hx))).trans ?_
      field_simp
      simpa [mul_comm] using hb
    · exact (shellKernel_integrable zero_le_one le_rfl hw).const_mul _
    · filter_upwards [shellKernel_tendsto w] with x hx
      exact hx.const_mul _
  refine tendsto_nhds_unique ht ?_
  refine (((tendsto_id.mono_left nhdsWithin_le_nhds).pow l).mul_const
    (1 / (2 * (l : ℝ) + 1) * legendre l ⟪v,w⟫_ℝ)).congr' ?_
  filter_upwards [hev] with a ha
  exact (shell_projection_lt (by linarith [ha.1]) ha.2 l hv hw).symm

def hpsUnit (v : Position) : Position := ‖v‖⁻¹ • v

theorem hpsUnit_norm {v : Position} (hv : v ≠ 0) : ‖hpsUnit v‖ = 1 := by
  rw [hpsUnit, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀
    (norm_pos_iff.mpr hv).ne']

private theorem shell_distance {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    {w x : Position} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) :
    ‖R • x - d • w‖ = max R d * ‖(min R d / max R d) • w - x‖ := by
  have hm := lt_min hR hd
  have hM : 0 < max R d := lt_of_lt_of_le hR (le_max_left _ _)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg hR.le,Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by positivity),
    hw,hx,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right, real_inner_comm w x]
  rcases le_total R d with h | h
  · rw [min_eq_left h, max_eq_right h]
    field_simp
  · rw [min_eq_right h, max_eq_left h]
    field_simp
    ring

/-- Projection against a point charge at z on the shell centred at c.
The case R = ‖z - c‖ is included. -/
theorem hpsSphere_projection (l : ℕ) {v c z : Position} (hv : ‖v‖ = 1)
    (hzc : z ≠ c) {R : ℝ} (hR : 0 < R) :
    ∫ x, legendre l ⟪v,x⟫_ℝ * (1 / ‖c + R • x - z‖) ∂sphereLaw =
      (min R ‖z-c‖)^l / (max R ‖z-c‖)^(l+1) *
        (1 / (2 * (l:ℝ) + 1) * legendre l ⟪v,hpsUnit (z-c)⟫_ℝ) := by
  have hd := norm_sub_pos_iff.mpr hzc
  have hw := hpsUnit_norm (sub_ne_zero.mpr hzc)
  have hM : 0 < max R ‖z-c‖ := lt_of_lt_of_le hR (le_max_left _ _)
  let q := min R ‖z-c‖ / max R ‖z-c‖
  have hq : 0 ≤ q := div_nonneg (le_min hR.le hd.le) hM.le
  have hq1 : q ≤ 1 := (div_le_one hM).mpr min_le_max
  have he : ∀ᵐ x ∂sphereLaw, legendre l ⟪v,x⟫_ℝ * (1 / ‖c + R • x - z‖) =
      (legendre l ⟪v,x⟫_ℝ * shellKernel q (hpsUnit (z-c)) x) / max R ‖z-c‖ := by
    filter_upwards [sphereLaw_unit] with x hx
    have h := shell_distance hR hd hw hx
    have hz : ‖z-c‖ • hpsUnit (z-c) = z-c := smul_inv_smul₀ hd.ne' _
    rw [hz, show R • x - (z - c) = c + R • x - z by abel] at h
    rw [h,shellKernel]
    dsimp [q]
    ring
  rw [integral_congr_ae he,integral_div,shell_projection hq hq1 l hv hw]
  unfold q
  rw [div_pow,pow_succ]
  ring

theorem hpsSphere_newton (c z : Position) {R : ℝ} (hR : 0 < R) :
    ∫ y, 1 / ‖y - z‖ ∂hpsSphere c R = 1 / max R ‖z - c‖ := by
  rw [hpsSphere,integral_map (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop)]
  by_cases hzc : z = c
  · subst z
    have h : ∀ᵐ x ∂sphereLaw, 1 / ‖c + R • x - c‖ = 1 / R := by
      filter_upwards [sphereLaw_unit] with x hx
      rw [add_sub_cancel_left,norm_smul,hx,Real.norm_of_nonneg hR.le,mul_one]
    rw [integral_congr_ae h]
    simp [max_eq_left hR.le]
  · simpa [legendre_zero] using
      hpsSphere_projection 0 (hpsUnit_norm (sub_ne_zero.mpr hzc)) hzc hR

theorem hpsSphere_potential_integrable (c z : Position) {R : ℝ} (hR : 0 < R) :
    Integrable (fun y => 1 / ‖y - z‖) (hpsSphere c R) := by
  by_contra h
  have he := hpsSphere_newton c z hR
  rw [integral_undef h] at he
  exact (by positivity : 0 < 1 / max R ‖z-c‖).ne he

theorem hpsSphere_overlap {c z : Position} (hcz : c ≠ z) {R T : ℝ} (hR : 0 < R)
    (hT : 0 < T) :
    (∫ y, ∫ w, 1 / ‖w-y‖ ∂hpsSphere z T ∂hpsSphere c R) ≤ 1 / ‖c-z‖ := by
  simp_rw [hpsSphere_newton z _ hT]
  have hc : Continuous (fun y => 1 / max T ‖y-z‖) :=
    continuous_const.div (g := fun y => max T ‖y-z‖) (by fun_prop) (fun y => (lt_of_lt_of_le hT (le_max_left _ _)).ne')
  refine (integral_mono_ae (hpsSphere_integrable hc c R)
    (hpsSphere_potential_integrable c z hR) ?_).trans ?_
  · filter_upwards [hpsSphere_ae_ne c z hR] with y hy
    exact one_div_le_one_div_of_le (norm_sub_pos_iff.mpr hy) (le_max_right _ _)
  · rw [hpsSphere_newton c z hR, norm_sub_rev z c]
    exact one_div_le_one_div_of_le (norm_sub_pos_iff.mpr hcz) (le_max_right _ _)

/-- Spherical average of the j-th radial power at unit centre distance. -/
def hpsAverage (j r : ℝ) : ℝ :=
  ((1+r)^(j+2) - (1-r)^(j+2)) / (2*r*(j+2))

theorem hpsAverage_pos {j r : ℝ} (hj : 0 < j) (hr : 0 < r) (hr1 : r ≤ 1/3) :
    0 < hpsAverage j r :=
  div_pos (sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith)))
    (by positivity)

theorem hpsAverage_interval {j r : ℝ} (hj : 0 < j) (hr : 0 < r) (hr1 : r ≤ 1/3) :
    (1/2 : ℝ) * (∫ t in (-1:ℝ)..1, (1 + r^2 + 2*r*t)^(j/2)) = hpsAverage j r := by
  rw [intervalIntegral.integral_comp_add_mul (fun t : ℝ => t^(j/2)) (by positivity : 2*r ≠ 0),
    integral_rpow (Or.inl (by linarith)), smul_eq_mul,
    show 1+r^2+2*r*1 = (1+r)^2 by ring, show 1+r^2+2*r*(-1) = (1-r)^2 by ring,
    ← Real.rpow_natCast_mul (by linarith : 0 ≤ 1+r),
    ← Real.rpow_natCast_mul (by linarith : 0 ≤ 1-r)]
  push_cast
  rw [show (2:ℝ) * (j/2+1) = j+2 by ring,hpsAverage]
  field_simp

theorem hpsAverage_denominator {r : ℝ} (hr : 0 < r) :
    (1/2 : ℝ) * (∫ t in (-1:ℝ)..1, (1+r*t)^(89/20:ℝ)) = hpsAverage (69/20) r := by
  rw [intervalIntegral.integral_comp_add_mul (fun t : ℝ => t^(89/20:ℝ)) hr.ne',
    integral_rpow (Or.inl (by norm_num)), smul_eq_mul, hpsAverage]
  norm_num [sub_eq_add_neg]
  ring

theorem hpsSphere_power {c x : Position} (hc : c ≠ 0) (hx : ‖x‖ = 1)
    {r : ℝ} (hr : 0 < r) (j : ℝ) :
    ‖c + (r*‖c‖) • x‖^j =
      ‖c‖^j * (1+r^2 + 2*r*⟪hpsUnit c,x⟫_ℝ)^(j/2) := by
  have hp := norm_pos_iff.mpr hc
  have he : ‖c + (r*‖c‖) • x‖^2 = ‖c‖^2 * (1+r^2 + 2*r*⟪hpsUnit c,x⟫_ℝ) := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by positivity),
      hx,hpsUnit,real_inner_smul_left]
    field_simp
    ring
  have hn : 0 ≤ 1+r^2 + 2*r*⟪hpsUnit c,x⟫_ℝ :=
    nonneg_of_mul_nonneg_right (by rw [← he]; positivity) (by positivity)
  have hpow (a : ℝ) (ha : 0 ≤ a) : (a^2)^(j/2) = a^j := by
    rw [← Real.rpow_natCast_mul ha]
    push_cast
    ring_nf
  rw [← hpow _ (norm_nonneg (c + (r*‖c‖) • x)), he, Real.mul_rpow (sq_nonneg _) hn,
    hpow _ hp.le]

theorem hpsSphere_moment {j r : ℝ} (hj : 0 < j) (hr : 0 < r) (hr1 : r ≤ 1/3)
    {c : Position} (hc : c ≠ 0) :
    ∫ y, ‖y‖^j ∂hpsSphere c (r*‖c‖) = ‖c‖^j * hpsAverage j r := by
  let f (t : ℝ) := (1+r^2+2*r*t)^(j/2)
  have hf : Continuous f := by
    unfold f
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by positivity))
  let e : Position := PiLp.single 2 2 1
  have hp : ‖hpsUnit c‖ = ‖e‖ := by simp [hpsUnit_norm hc,e]
  have hav : ∫ x, f ⟪hpsUnit c,x⟫_ℝ ∂sphereLaw = hpsAverage j r := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun x => ⟪hpsUnit c,x⟫_ℝ) sphereLaw)
        hf.aestronglyMeasurable, equal_norm_projection hp,integral_map (by fun_prop)
        hf.aestronglyMeasurable]
    have he (x : Position) : ⟪e,x⟫_ℝ = x 2 := by simp [e,EuclideanSpace.inner_single_left]
    refine Eq.trans (integral_congr_ae ?_) ((sphereLaw_continuous f hf).trans
      (hpsAverage_interval hj hr hr1))
    exact ae_of_all _ fun x => congrArg f (he x)
  rw [hpsSphere,integral_map (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop),
    ← hav, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [sphereLaw_unit] with x hx using hpsSphere_power hc hx hr j

theorem hpsSphere_fourier (c : Position) {R : ℝ} (hR : 0 < R) :
    ∃ C ≥ 0, ∀ k : Position, ‖charFun (hpsSphere c R) k‖ ≤ C / (1 + ‖k‖) := by
  obtain ⟨C,hC,h⟩ := sphereLaw_poly_fourier_decay 1
  refine ⟨C * max 1 (1/R), by positivity, fun k => ?_⟩
  have he : hpsSphere c R = (sphereLaw.map (fun x => R • x)).map (c + ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [he, charFun_map_const_add, norm_mul, Complex.norm_exp_ofReal_mul_I,mul_one,
    charFun_map_smul]
  have hb : ‖charFun sphereLaw (R • k)‖ ≤ C / (1 + ‖R • k‖) := by
    rw [charFun_apply]
    simpa only [Polynomial.eval_one,Complex.ofReal_one,one_mul,real_inner_comm (R • k),
      mul_comm Complex.I] using h (R • k)
  refine hb.trans ?_
  rw [norm_smul,Real.norm_of_nonneg hR.le,div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [mul_add,mul_one]
  apply add_le_add (le_max_left _ _)
  calc
    _ = (1/R) * (R * ‖k‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

def hpsMixture {N : ℕ} (x : Fin N → Position) (r : ℝ) : Measure Position :=
  (ENNReal.ofReal N)⁻¹ • Measure.sum (fun i => hpsSphere (x i) (r*‖x i‖))

theorem hpsMixture_probability {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Position) (r : ℝ) :
    IsProbabilityMeasure (hpsMixture x r) := by
  have h0 : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  constructor
  rw [hpsMixture,smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp [ENNReal.inv_mul_cancel h0]

private theorem sobolev_of_decay {μ : Measure Position} [IsFiniteMeasure μ] (C : ℝ)
    (hchar_bound : ∀ k : Position, ‖charFun μ k‖ ≤ C / (1 + ‖k‖)) :
    Integrable (fun k : Position => ‖charFun μ k‖^2 / (1 + ‖k‖^2)) := by
  have hbase : Integrable (fun k : Position => (2 * C^2) * (1 + ‖k‖)^(-(4 : ℝ))) volume := by
    have hfin : (Module.finrank ℝ Position : ℝ) < (4 : ℝ) := by
      simp [Position]; norm_num
    exact (integrable_one_add_norm hfin).const_mul (2 * C^2)
  refine hbase.mono' ?_ (ae_of_all _ fun k => ?_)
  · have hc_char : Continuous (fun k : Position => charFun μ k) := continuous_charFun
    exact ((hc_char.norm.pow 2).div (continuous_const.add (continuous_norm.pow 2))
      (fun k => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖k‖)).ne')).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖charFun μ k‖^2 ≤ (C / (1 + ‖k‖))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hchar_bound k) 2
    have h2 : (1 + ‖k‖)^2 ≤ 2 * (1 + ‖k‖^2) := by nlinarith [sq_nonneg (1 - ‖k‖)]
    have hpos1 : 0 < 1 + ‖k‖ := by positivity
    have hpos2 : 0 < 1 + ‖k‖^2 := by positivity
    have hrpow : (1 + ‖k‖)^(-(4 : ℝ)) = 1 / (1 + ‖k‖)^4 := by
      rw [Real.rpow_neg hpos1.le, one_div]; norm_cast
    rw [hrpow]
    calc ‖charFun μ k‖^2 / (1 + ‖k‖^2)
        ≤ (C / (1 + ‖k‖))^2 / (1 + ‖k‖^2) := div_le_div_of_nonneg_right h1 hpos2.le
      _ = C^2 / ((1 + ‖k‖)^2 * (1 + ‖k‖^2)) := by rw [div_pow, div_div]
      _ ≤ C^2 / ((1 + ‖k‖)^2 * ((1 + ‖k‖)^2 / 2)) := by
          apply div_le_div_of_nonneg_left (sq_nonneg C) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (2 * C^2) * (1 / (1 + ‖k‖)^4) := by field_simp

theorem hpsMixture_sobolev {N : ℕ} (hN : 1 ≤ N) {x : Fin N → Position}
    (hx : ∀ i, x i ≠ 0) {r : ℝ} (hr : 0 < r) :
    Integrable (fun k : Position => ‖charFun (hpsMixture x r) k‖^2 / (1 + ‖k‖^2)) := by
  let σ := fun i => hpsSphere (x i) (r*‖x i‖)
  let _ := hpsMixture_probability hN x r
  have hdec (i : Fin N) : ∃ C ≥ 0, ∀ k : Position, ‖charFun (σ i) k‖ ≤ C / (1 + ‖k‖) :=
    hpsSphere_fourier _ (mul_pos hr (norm_pos_iff.mpr (hx i)))
  choose C _ hC using hdec
  apply sobolev_of_decay ((N:ℝ)⁻¹ * ∑ i, C i)
  intro k
  have he : charFun (hpsMixture x r) k =
      (N:ℝ)⁻¹ • ∑ i, charFun (σ i) k := by
    rw [charFun_apply,hpsMixture,integral_smul_measure,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity)]
    have hi : Integrable (fun y : Position => Complex.exp (⟪y,k⟫_ℝ * Complex.I))
        (Measure.sum σ) := by
      refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [integral_sum_measure hi,tsum_fintype]
    rfl
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),mul_div_assoc,Finset.sum_div]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
    fun i _ => hC i k)) (by positivity)

theorem hpsMixture_moment {N : ℕ} {x : Fin N → Position} (hx : ∀ i, x i ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    ∫⁻ y, radialMomentWeight (89/20) y ∂hpsMixture x r =
      (ENNReal.ofReal N)⁻¹ * ENNReal.ofReal
        ((∑ i, ‖x i‖^(69/20:ℝ)) * hpsAverage (69/20) r) := by
  rw [hpsMixture,lintegral_smul_measure,smul_eq_mul,lintegral_sum_measure,tsum_fintype,
    Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity)
      (hpsAverage_pos (by norm_num) hr hr1).le)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold radialMomentWeight
  rw [show (89:ℝ)/20 - 1 = 69/20 by norm_num, ← hpsSphere_moment (by norm_num) hr hr1 (hx i)]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hpsSphere_integrable (by fun_prop (disch := norm_num)) _ _) (ae_of_all _ fun _ => by positivity)).symm

def hpsTrial {N : ℕ} (hN : 1 ≤ N) {x : Fin N → Position} (hx : ∀ i, x i ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) : CoulombTrial (89/20) where
  measure := hpsMixture x r
  probability := hpsMixture_probability hN x r
  sobolev := hpsMixture_sobolev hN hx hr
  moment_pos := by
    rw [hpsMixture_moment hx hr hr1]
    apply ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    apply (ENNReal.ofReal_pos.mpr _).ne'
    apply mul_pos _ (hpsAverage_pos (by norm_num) hr hr1)
    exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (norm_pos_iff.mpr (hx i)) _)
      ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  moment_finite := by
    rw [hpsMixture_moment hx hr hr1]
    have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')
      ENNReal.ofReal_ne_top

/-- Ordered term after performing the integration over the unweighted second shell. -/
def hpsInteraction (c z : Position) (r : ℝ) : ℝ :=
  ∫ y, ‖y‖^(89/20:ℝ) * (1 / max (r*‖z‖) ‖y-z‖) ∂hpsSphere c (r*‖c‖)

theorem hpsInteraction_integrable (c : Position) {z : Position} (hz : z ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => ‖y‖^(89/20:ℝ) * (1 / max (r*‖z‖) ‖y-z‖)) (hpsSphere c (r*‖c‖)) := by
  apply hpsSphere_integrable
  exact Continuous.mul (f := fun y : Position => ‖y‖^(89/20:ℝ))
    (by fun_prop (disch := norm_num)) (continuous_const.div (g := fun y => max (r*‖z‖) ‖y-z‖) (by fun_prop)
    (fun _ => (lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hz)) (le_max_left _ _)).ne'))

theorem hpsInteraction_nonneg (c z : Position) (r : ℝ) : 0 ≤ hpsInteraction c z r :=
  integral_nonneg fun _ => by positivity

theorem hpsInteraction_self {c : Position} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1/3) :
    hpsInteraction c c r = hpsAverage (89/20) r / r * ‖c‖^(69/20:ℝ) := by
  have hp := norm_pos_iff.mpr hc
  have he : ∀ᵐ y ∂hpsSphere c (r*‖c‖), ‖y-c‖ = r*‖c‖ := by
    rw [hpsSphere,ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    filter_upwards [sphereLaw_unit] with x hx
    rw [add_sub_cancel_left,norm_smul,hx,Real.norm_of_nonneg (by positivity),mul_one]
  have he' : ∀ᵐ y ∂hpsSphere c (r*‖c‖), ‖y‖^(89/20:ℝ) * (1 / max (r*‖c‖) ‖y-c‖) =
      ‖y‖^(89/20:ℝ) * (1 / (r*‖c‖)) := by
    filter_upwards [he] with y hy
    rw [hy,max_self]
  rw [hpsInteraction,integral_congr_ae he',integral_mul_const,
    hpsSphere_moment (by norm_num) hr hr1 hc]
  have hpow : ‖c‖^(89/20:ℝ) = ‖c‖^(69/20:ℝ) * ‖c‖ := by
    rw [← Real.rpow_add_one hp.ne']
    norm_num
  rw [hpow]
  field_simp

def orderedWeight (p : Position × Position) : ℝ≥0∞ :=
  ENNReal.ofReal (‖p.1‖^(89/20:ℝ)) / ENNReal.ofReal (dist p.1 p.2)

private theorem orderedWeight_meas : Measurable orderedWeight := by
  unfold orderedWeight
  fun_prop

-- The two halves of the symmetric weight have equal integrals by swapping coordinates.
private theorem energy_ordered (μ : Measure Position) [IsFiniteMeasure μ] :
    ∫⁻ p, coulombWeight (89/20) p ∂(μ.prod μ) = ∫⁻ p, orderedWeight p ∂(μ.prod μ) := by
  have he (p : Position × Position) : coulombWeight (89/20) p =
      (2:ℝ≥0∞)⁻¹ * (orderedWeight p + orderedWeight p.swap) := by
    unfold coulombWeight orderedWeight
    simp only [Prod.fst_swap,Prod.snd_swap,dist_comm p.2 p.1]
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_ofNat]
    simp only [ENNReal.div_eq_inv_mul]
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (by simp),lintegral_add_left orderedWeight_meas,
    lintegral_prod_swap,← two_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]

private theorem energy_pair (c : Position) {z : Position} (hz : z ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ p, orderedWeight p ∂((hpsSphere c (r*‖c‖)).prod (hpsSphere z (r*‖z‖))) =
      ENNReal.ofReal (hpsInteraction c z r) := by
  have hT := mul_pos hr (norm_pos_iff.mpr hz)
  unfold hpsInteraction
  rw [lintegral_prod _ orderedWeight_meas.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal (hpsInteraction_integrable c hz hr)
      (ae_of_all _ fun _ => by positivity)]
  refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.ofReal_mul (by positivity), ← hpsSphere_newton z y hT,
    ofReal_integral_eq_lintegral_ofReal (hpsSphere_potential_integrable z y hT)
      (ae_of_all _ fun _ => by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hpsSphere_ae_ne z y hT] with w hw
  change ENNReal.ofReal (‖y‖^(89/20:ℝ)) / ENNReal.ofReal (dist y w) = _
  rw [dist_comm,dist_eq_norm,ENNReal.ofReal_div_of_pos (norm_sub_pos_iff.mpr hw),
    ENNReal.ofReal_one,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,mul_one,mul_comm]

theorem hpsMixture_energy {N : ℕ} {x : Fin N → Position} (hx : ∀ i, x i ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ p, coulombWeight (89/20) p ∂((hpsMixture x r).prod (hpsMixture x r)) =
      ((ENNReal.ofReal N)⁻¹ * (ENNReal.ofReal N)⁻¹) *
        ENNReal.ofReal (∑ i, ∑ j, hpsInteraction (x i) (x j) r) := by
  let σ := fun i => hpsSphere (x i) (r*‖x i‖)
  have hraw : ∫⁻ p, orderedWeight p ∂((Measure.sum σ).prod (Measure.sum σ)) =
      ENNReal.ofReal (∑ i, ∑ j, hpsInteraction (x i) (x j) r) := by
    rw [lintegral_prod _ orderedWeight_meas.aemeasurable,lintegral_sum_measure,tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
        fun j _ => hpsInteraction_nonneg _ _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [lintegral_sum_measure,tsum_fintype]
    rw [lintegral_finsetSum _ (fun j _ => Measurable.lintegral_prod_right' orderedWeight_meas),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => hpsInteraction_nonneg _ _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lintegral_prod _ orderedWeight_meas.aemeasurable]
    exact energy_pair (x i) (hx j) hr
  unfold hpsMixture
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    lintegral_smul_measure,smul_eq_mul,energy_ordered,hraw]

/-- The weighted Coulomb quotient of the mixture, with the normalization removed. -/
theorem hpsMixture_variation {N : ℕ} (hN : 1 ≤ N) {x : Fin N → Position}
    (hx : ∀ i, x i ≠ 0) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    (beta3D (89/20)).toReal * N * ((∑ i, ‖x i‖^(69/20:ℝ)) * hpsAverage (69/20) r) ≤
      ∑ i, ∑ j, hpsInteraction (x i) (x j) r := by
  let trial := hpsTrial hN hx hr hr1
  have h := (ENNReal.le_div_iff_mul_le (Or.inl trial.moment_pos.ne')
    (Or.inl trial.moment_finite)).mp (beta3D_le_trial trial)
  change beta3D (89/20) * (∫⁻ y, radialMomentWeight (89/20) y ∂hpsMixture x r) ≤
    ∫⁻ p, coulombWeight (89/20) p ∂((hpsMixture x r).prod (hpsMixture x r)) at h
  rw [hpsMixture_moment hx hr hr1,hpsMixture_energy hx hr] at h
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hf := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne'
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hf hf)
    ENNReal.ofReal_ne_top) h
  have hn : 0 ≤ (∑ i, ‖x i‖^(69/20:ℝ)) * hpsAverage (69/20) r :=
    mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))
      (hpsAverage_pos (by norm_num) hr hr1).le
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal hn,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
      fun _ _ => hpsInteraction_nonneg _ _ _)] at hl
  field_simp at hl
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hl

end
end AtomicIonization.Unconditional
