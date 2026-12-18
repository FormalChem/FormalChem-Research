import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.VariationalBridge
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CeilingSharpBridge

/-!
# Non-power radial weights on the `CoulombTrial` quotient

This file sets up the non-power radial functional used in the W4
obstruction analysis, generalising the power weight `r ↦ r ^ (s - 1)` of
`W4Ionization.Universal.coulombWeight` to a weight `r ↦ r ^ (s - 1) * g r` where
`g : ℝ → ℝ` is a bounded measurable profile.

The kernel is written with the *numerator* weight `r · f r` and the *denominator* weight
`f r`, both in `ℝ≥0∞` so that the `0⁻¹ = 0` artefact of real division is avoided and
Tonelli's theorem applies without integrability side conditions.

* `weightedCoulombKernel f p` — the pairwise kernel `(‖p.1‖ f‖p.1‖ + ‖p.2‖ f‖p.2‖)/2 / ‖p.1 - p.2‖`.
* `weightedMoment f x` — the radial moment `f‖x‖`.
* `betaRadialWeight f s` — the infimum over `CoulombTrial s` of the weighted quotient.

For `1 ≤ s` and the power profile `f r = r ^ (s - 1)` these reduce exactly to the objects of
`CoulombVariation.lean` (`coulombWeight s`, `radialMomentWeight s`, `beta3D s`).

The modulated quotient can change under dilation. The reduction averages the
numerator and denominator inequalities over logarithmic dilations of the trial
measure after cancelling their common power factor.
-/

namespace W4Ionization.Obstructions

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Three-dimensional position space, identified with the `CoulombVariation` one. -/
abbrev Point3D : Type := W4Ionization.Universal.Position

/-- Non-power Coulomb kernel, with numerator weight `r · f r`. -/
def weightedCoulombKernel (f : ℝ → ℝ) (p : Point3D × Point3D) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖p.1‖ * f ‖p.1‖ + ‖p.2‖ * f ‖p.2‖) / 2) / ENNReal.ofReal (dist p.1 p.2)

/-- Radial moment with weight `f`. -/
def weightedMoment (f : ℝ → ℝ) (x : Point3D) : ℝ≥0∞ :=
  ENNReal.ofReal (f ‖x‖)

/-- The infimal weighted Coulomb quotient over `CoulombTrial s`. -/
def betaRadialWeight (f : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨅ trial : W4Ionization.Universal.CoulombTrial s,
    (∫⁻ p, weightedCoulombKernel f p ∂(trial.measure.prod trial.measure)) /
      (∫⁻ x, weightedMoment f x ∂trial.measure)

/-- The defining infimum property: `betaRadialWeight` lies below every trial quotient. -/
theorem betaRadialWeight_le_trial {f : ℝ → ℝ} {s : ℝ}
    (trial : W4Ionization.Universal.CoulombTrial s) :
    betaRadialWeight f s ≤
      (∫⁻ p, weightedCoulombKernel f p ∂(trial.measure.prod trial.measure)) /
        (∫⁻ x, weightedMoment f x ∂trial.measure) :=
  iInf_le _ trial

open W4Ionization.Universal Filter Topology
open scoped RealInnerProductSpace Real

private def gaussian (k : Position) := Real.exp (-Real.pi * ‖k‖ ^ 2)

private lemma gaussian_int : Integrable gaussian := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (Real.pi : ℂ).re from Real.pi_pos) 0 (0 : Position)).norm
  unfold gaussian
  simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h

-- Fourier inversion of the Gaussian gives a nonnegative integrand equal to one at zero.
private lemma gaussian_char (μ : Measure Position) [IsProbabilityMeasure μ] (R : ℝ) :
    μ.real {0} ≤ ‖∫ k, (gaussian k : ℂ) * charFun μ (R • k)‖ := by
  let F := fun (k x : Position) =>
    (gaussian k : ℂ) * Complex.exp (↑⟪x, R • k⟫ * Complex.I)
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (gaussian_int.comp_fst (ν := μ)).mono' (by unfold Function.uncurry F gaussian; fun_prop)
    exact ae_of_all _ fun p => by
      change ‖(gaussian p.1 : ℂ) * Complex.exp (↑⟪p.2, R • p.1⟫ * Complex.I)‖ ≤ gaussian p.1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < gaussian p.1 from Real.exp_pos _)]
  have he (x : Position) : (∫ k, F k x) =
      ↑(Real.exp (-‖R • x‖ ^ 2 / (4 * Real.pi))) := by
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (show 0 < (Real.pi : ℂ).re from Real.pi_pos) Complex.I (R • x)
    rw [div_self (by exact_mod_cast Real.pi_ne_zero), Complex.one_cpow, one_mul,
      Complex.I_sq, neg_one_mul] at h
    push_cast
    refine Eq.trans ?_ h
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      simp [F, gaussian, Complex.exp_add, real_inner_smul_left, inner_smul_right, mul_comm]
  have eq : (∫ k, (gaussian k : ℂ) * charFun μ (R • k)) =
      ↑(∫ x, Real.exp (-‖R • x‖ ^ 2 / (4 * Real.pi)) ∂μ) := by
    simp_rw [charFun_apply, ← integral_const_mul]
    change (∫ k, ∫ x, F k x ∂μ) = _
    rw [integral_integral_swap hi]
    simp_rw [he, integral_complex_ofReal]
  rw [eq, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have hb : Integrable (fun x : Position => Real.exp (-‖R • x‖ ^ 2 / (4 * Real.pi))) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  have h := integral_mono ((integrable_const (1 : ℝ) (μ := μ)).indicator
    (measurableSet_singleton (0 : Position))) hb (fun x => by
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx, (Real.exp_pos _).le])
  rw [integral_indicator (measurableSet_singleton (0 : Position))] at h
  simpa [measureReal_def] using h

private def spectral (μ : Measure Position) (k : Position) :=
  ‖charFun μ k‖ ^ 2 / (1 + ‖k‖ ^ 2)

private lemma spectral_estimate (μ : Measure Position) (k : Position)
    {R : ℝ} (hR : 1 ≤ R) (a : ℝ) :
    a * ‖(gaussian k : ℂ) * charFun μ (R • k)‖ ≤
      a ^ 2 * gaussian k + R ^ 2 * spectral μ (R • k) := by
  have hg : 0 < gaussian k := Real.exp_pos _
  have he : gaussian k * (1 + ‖k‖ ^ 2) ≤ 1 := by
    unfold gaussian
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    nlinarith [Real.add_one_le_exp (Real.pi * ‖k‖ ^ 2), Real.pi_gt_three,
      mul_nonneg (show 0 ≤ Real.pi - 1 by linarith [Real.pi_gt_three]) (sq_nonneg ‖k‖)]
  have h : gaussian k * ‖charFun μ (R • k)‖ ^ 2 ≤ R ^ 2 * spectral μ (R • k) := by
    rw [spectral, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg R),
      mul_nonneg hg.le (show 0 ≤ R ^ 2 - 1 by nlinarith)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  nlinarith only [h, mul_nonneg hg.le (sq_nonneg (a - ‖charFun μ (R • k)‖)),
    mul_nonneg hg.le (sq_nonneg a), mul_nonneg hg.le (sq_nonneg ‖charFun μ (R • k)‖)]

-- Dilating frequency by R costs R² in the Sobolev weight and gains R⁻³ in volume.
-- Let R tend to infinity first, then send the auxiliary parameter a to zero.
private lemma away_zero {s : ℝ} (T : CoulombTrial s) : ∀ᵐ x ∂T.measure, 0 < ‖x‖ := by
  let _ := T.probability
  let μ := T.measure
  have hi : Integrable (spectral μ) := T.sobolev
  have bound (a : ℝ) (ha : 0 < a) :
      μ.real {0} ≤ a * ∫ k, gaussian k := by
    apply le_of_mul_le_mul_left _ ha
    rw [← mul_assoc, ← sq]
    have ht : Tendsto (fun R : ℝ => a ^ 2 * (∫ k, gaussian k) +
        R⁻¹ * ∫ k, spectral μ k) atTop (𝓝 (a ^ 2 * ∫ k, gaussian k)) := by
      simpa using (tendsto_const_nhds (x := a ^ 2 * ∫ k, gaussian k)).add
        (tendsto_inv_atTop_zero.mul_const (∫ k, spectral μ k))
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hp : 0 < R := by linarith
    have h1 := gaussian_int.const_mul (a ^ 2)
    have h2 := ((integrable_comp_smul_iff volume (spectral μ) hp.ne').mpr hi).const_mul (R ^ 2)
    apply (mul_le_mul_of_nonneg_left (gaussian_char μ R) ha.le).trans
    conv_lhs =>
      lhs
      rw [show a = ‖(a : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]]
    rw [← norm_mul, ← integral_const_mul]
    refine (norm_integral_le_of_norm_le (h1.add h2) ?_).trans ?_
    · exact ae_of_all _ fun k => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
        exact spectral_estimate μ k hR a
    simp only [Pi.add_apply]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg _ _ R (hR := hp.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
    exact le_of_eq (by field_simp)
  have hz : μ.real {0} ≤ 0 := by
    have h : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (show Tendsto (fun a : ℝ => a * ∫ k, gaussian k) (𝓝[>] 0) (𝓝 0) by
        simpa using h.mul_const (∫ k, gaussian k))
    exact eventually_mem_nhdsWithin.mono fun a ha => bound a ha
  have hnull : μ {0} = 0 := (ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm hz (measureReal_nonneg)) |>.resolve_right (measure_ne_top _ _)
  simp only [norm_pos_iff, ae_iff, not_not]
  exact hnull

private def window (n : ℕ) := volume.restrict (Set.Ioc 0 ((n : ℝ) + 1))
private instance (n : ℕ) : IsFiniteMeasure (window n) := by unfold window; infer_instance

private def total (g : ℝ → ℝ) (n : ℕ) :=
  ∫ t in (0 : ℝ)..((n : ℝ) + 1), g (Real.exp t)

private def mean (g : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (total g n))⁻¹ *
    ∫⁻ t, ENNReal.ofReal (g (Real.exp t * r)) ∂window n

-- Normalize by the actual window integral. Only the two end intervals depend on log r.
private lemma mean_limit {c C : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ r : ℝ, 0 < r → c ≤ g r ∧ g r ≤ C) {r : ℝ} (hr : 0 < r) :
    (∀ n, mean g n r ≤ ENNReal.ofReal (C / c)) ∧
      Tendsto (fun n => mean g n r) atTop (𝓝 1) := by
  let f := fun t => g (Real.exp t)
  let a := Real.log r
  have b (t : ℝ) : c ≤ f t ∧ f t ≤ C := hb _ (Real.exp_pos _)
  have bd (t : ℝ) : ‖f t‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_pos (hc.trans_le (b t).1)]
    exact (b t).2
  have hi (d u v : ℝ) : IntervalIntegrable (fun t => f (t + d)) volume u v := by
    apply intervalIntegrable_iff.mpr
    exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := C))).mono'
      (by apply Measurable.aestronglyMeasurable; unfold f; fun_prop) (ae_of_all _ fun t => bd _)
  have hf (u v : ℝ) : IntervalIntegrable f volume u v := by simpa using hi 0 u v
  let J := fun n : ℕ => ∫ t in (0 : ℝ)..((n : ℝ) + 1), f (t + a)
  have low (n : ℕ) : c * (n + 1 : ℝ) ≤ total g n := by
    simpa [total, f, mul_comm] using intervalIntegral.integral_mono_on
      (show (0 : ℝ) ≤ n + 1 by positivity) (intervalIntegrable_const (c := c))
      (hf 0 (n + 1)) (fun t _ => (b t).1)
  have pos (n : ℕ) : 0 < total g n := lt_of_lt_of_le (by positivity) (low n)
  have eq (n : ℕ) : mean g n r = ENNReal.ofReal (J n / total g n) := by
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    rw [mean, ENNReal.ofReal_div_of_pos (pos n), div_eq_mul_inv, mul_comm, show J n =
      ∫ t, f (t + a) ∂window n from intervalIntegral.integral_of_le hn,
      ofReal_integral_eq_lintegral_ofReal (μ := window n) (f := fun t => f (t + a)) (hi a 0 (n + 1)).1
        (ae_of_all _ fun t => (hc.trans_le (b (t + a)).1).le)]
    simp [f, a, Real.exp_add, Real.exp_log hr]
  constructor
  · intro n
    rw [eq]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ (pos n) hc).mpr
    have hu : J n ≤ C * (n + 1 : ℝ) := by
      simpa [J, mul_comm] using intervalIntegral.integral_mono_on
        (show (0 : ℝ) ≤ n + 1 by positivity) (hi a 0 (n + 1))
        (intervalIntegrable_const (c := C)) (fun t _ => (b (t + a)).2)
    nlinarith only [mul_le_mul_of_nonneg_right hu hc.le,
      mul_le_mul_of_nonneg_left (low n) (hc.trans_le ((b 0).1.trans (b 0).2)).le]
  · have err (n : ℕ) : |J n - total g n| ≤ 2 * (C * |a|) := by
      let L := (n : ℝ) + 1
      have edge (v : ℝ) : |∫ t in v..v + a, f t| ≤ C * |a| := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
          (a := v) (b := v + a) (f := f) (fun t _ => bd t)
      have e : J n - total g n = (∫ t in L..L + a, f t) - ∫ t in 0..0 + a, f t := by
        unfold J total
        rw [intervalIntegral.integral_comp_add_right]
        change (∫ t in 0 + a..L + a, f t) - (∫ t in 0..L, f t) = _
        linarith only [intervalIntegral.integral_add_adjacent_intervals (hf 0 L) (hf L (L+a)),
          intervalIntegral.integral_add_adjacent_intervals (hf 0 (0+a)) (hf (0+a) (L+a))]
      rw [e, two_mul]
      exact (abs_sub _ _).trans (add_le_add (edge L) (edge 0))
    have ht : Tendsto (total g) atTop atTop := tendsto_atTop_mono low
      ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop hc)
    have lim : Tendsto (fun n => J n / total g n) atTop (𝓝 1) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (fun n => norm_nonneg _) ?_
        (ht.const_div_atTop (2 * (C * |a|)))
      intro n
      rw [Real.norm_eq_abs, div_sub_one (pos n).ne', abs_div, abs_of_pos (pos n)]
      exact div_le_div_of_nonneg_right (err n) (pos n).le
    simp_rw [eq]
    simpa using ENNReal.tendsto_ofReal lim


private def modulated {X : Type} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ≥0∞) (r : X → ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  ∫⁻ x, w x * ENNReal.ofReal (g (Real.exp t * r x)) ∂μ

-- Tonelli moves the window inside. The bound C / c is used only for domination.
private lemma average_limit {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {w : X → ℝ≥0∞} {r : X → ℝ} (hw : Measurable w) (hr : Measurable r)
    (hp : ∀ᵐ x ∂μ, 0 < r x) (hfin : (∫⁻ x, w x ∂μ) ≠ ∞)
    {c C : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ r : ℝ, 0 < r → c ≤ g r ∧ g r ≤ C) :
    Tendsto (fun n => (ENNReal.ofReal (total g n))⁻¹ *
      ∫⁻ t, modulated μ w r g t ∂window n) atTop (𝓝 (∫⁻ x, w x ∂μ)) := by
  have hm (n : ℕ) : Measurable (fun x => mean g n (r x)) := by
    unfold mean
    apply Measurable.const_mul
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  have eq (n : ℕ) : (ENNReal.ofReal (total g n))⁻¹ *
      (∫⁻ t, modulated μ w r g t ∂window n) = ∫⁻ x, w x * mean g n (r x) ∂μ := by
    unfold modulated
    rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop),
      ← lintegral_const_mul _ (show Measurable (fun x =>
        ∫⁻ t, w x * ENNReal.ofReal (g (Real.exp t * r x)) ∂window n) by
          apply Measurable.lintegral_prod_right
          unfold Function.uncurry
          fun_prop)]
    apply lintegral_congr
    intro x
    rw [lintegral_const_mul _ (by fun_prop), mul_left_comm]
    rfl
  simp_rw [eq]
  apply tendsto_lintegral_of_dominated_convergence (fun x => w x * ENNReal.ofReal (C / c))
    (fun n => hw.mul (hm n))
  · intro n
    filter_upwards [hp] with x hx
    exact mul_le_mul_right (mean_limit hc hg hb hx |>.1 n) _
  · rw [lintegral_mul_const _ hw]
    exact ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  · filter_upwards [hp] with x hx
    simpa using ENNReal.Tendsto.mul (tendsto_const_nhds (x := w x))
      (Or.inr ENNReal.one_ne_top) (mean_limit hc hg hb hx).2 (Or.inl one_ne_zero)

private lemma dilation {s : ℝ} (T : CoulombTrial s) {R : ℝ} (hR : 0 < R) :
    ∃ U : CoulombTrial s, U.measure = T.measure.map (R • ·) := by
  let _ := T.probability
  have hm : Measurable (fun x : Position => R • x) := by fun_prop
  have hw : Measurable (radialMomentWeight s) := by unfold radialMomentWeight; fun_prop
  have eq : (∫⁻ x, radialMomentWeight s x ∂T.measure.map (R • ·)) =
      ENNReal.ofReal (R ^ (s - 1)) * ∫⁻ x, radialMomentWeight s x ∂T.measure := by
    rw [lintegral_map hw hm, ← lintegral_const_mul _ hw]
    apply lintegral_congr
    intro x
    rw [radialMomentWeight, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.mul_rpow hR.le (norm_nonneg x), ENNReal.ofReal_mul (by positivity)]
    rfl
  refine ⟨⟨_, Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.mpr T.probability,
    ?_, ?_, ?_⟩, rfl⟩
  · have hi : Integrable (spectral T.measure) := T.sobolev
    have h := ((integrable_comp_smul_iff volume _ hR.ne').mpr hi).const_mul (1 + R ^ 2)
    apply h.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    apply ae_of_all
    intro k
    rw [charFun_map_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), spectral,
      ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), norm_smul,
      Real.norm_eq_abs, abs_of_pos hR, mul_pow]
    nlinarith only [sq_nonneg (‖charFun T.measure (R • k)‖ * R),
      sq_nonneg (‖charFun T.measure (R • k)‖ * ‖k‖)]
  · rw [eq]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' T.moment_pos.ne'
  · rw [eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top T.moment_finite


-- Symmetry lets both integrals use the same single-radius convergence lemma.
private def halfKernel (s : ℝ) (p : Position × Position) :=
  ENNReal.ofReal (‖p.1‖ ^ s / 2) / ENNReal.ofReal (dist p.1 p.2)

private lemma symmetrize {μ : Measure Position} [IsProbabilityMeasure μ]
    {F : Position × Position → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p + F p.swap ∂μ.prod μ) = 2 * ∫⁻ p, F p ∂μ.prod μ := by
  rw [lintegral_add_left hF, ← lintegral_map hF measurable_swap, Measure.prod_swap, two_mul]

private lemma energy_eq {μ : Measure Position} [IsProbabilityMeasure μ] (s : ℝ) :
    (∫⁻ p, coulombWeight s p ∂μ.prod μ) =
      2 * ∫⁻ p, halfKernel s p ∂μ.prod μ := by
  rw [← symmetrize (F := halfKernel s) (by unfold halfKernel; fun_prop)]
  apply lintegral_congr
  rintro ⟨x,y⟩
  simp only [coulombWeight, halfKernel, Prod.swap_prod_mk]
  rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.add_div, dist_comm y x]

private lemma scaled_kernel {s : ℝ} (hs : 1 ≤ s)
    {g : ℝ → ℝ} (hg : ∀ r : ℝ, 0 < r → 0 ≤ g r)
    {R : ℝ} (hR : 0 < R) (x y : Position) :
    weightedCoulombKernel (fun r => r ^ (s - 1) * g r) (R • x, R • y) =
      ENNReal.ofReal (R ^ (s - 1)) *
        (halfKernel s (x,y) * ENNReal.ofReal (g (R * ‖x‖)) +
         halfKernel s (y,x) * ENNReal.ofReal (g (R * ‖y‖))) := by
  have pow (z : Position) : ‖z‖ ^ (s - 1) * ‖z‖ = ‖z‖ ^ s := by
    simpa using (Real.rpow_add_of_nonneg (norm_nonneg z) (sub_nonneg.mpr hs)
      (show (0 : ℝ) ≤ 1 by norm_num)).symm
  let A := fun z : Position => R * ‖z‖ * ((R * ‖z‖) ^ (s - 1) * g (R * ‖z‖)) / 2
  have hn (z : Position) : 0 ≤ A z := by
    by_cases hz : z = 0
    · simp [A,hz]
    have h := hg _ (mul_pos hR (norm_pos_iff.mpr hz))
    unfold A
    positivity
  have e (z : Position) : ENNReal.ofReal (A z) =
      ENNReal.ofReal R * (ENNReal.ofReal (R ^ (s - 1)) *
        (ENNReal.ofReal (‖z‖ ^ s / 2) * ENNReal.ofReal (g (R * ‖z‖)))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hR.le]
    unfold A
    rw [Real.mul_rpow hR.le (norm_nonneg z), ← pow z]
    ring_nf
  simp only [weightedCoulombKernel, norm_smul, dist_smul₀, Real.norm_eq_abs, abs_of_pos hR]
  rw [add_div, ENNReal.ofReal_add (hn x) (hn y), e, e, ← mul_add,
    ENNReal.ofReal_mul hR.le, ENNReal.mul_div_mul_left _ _
      (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top]
  simp only [halfKernel, dist_comm y x, div_eq_mul_inv, add_mul, mul_add]
  congr 1 <;> ac_rfl

private lemma pointwise_bound {s : ℝ} (hs : 1 ≤ s) (T : CoulombTrial s)
    {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ r : ℝ, 0 < r → 0 ≤ g r) (t : ℝ) :
    betaRadialWeight (fun r => r ^ (s - 1) * g r) s *
      modulated T.measure (radialMomentWeight s) (fun x => ‖x‖) g t ≤
    2 * modulated (T.measure.prod T.measure) (halfKernel s) (fun p => ‖p.1‖) g t := by
  let _ := T.probability
  let R := Real.exp t
  have hR : 0 < R := Real.exp_pos _
  let f := fun r : ℝ => r ^ (s - 1) * g r
  let D := fun x : Position => R • x
  let q := ENNReal.ofReal (R ^ (s - 1))
  let F := fun p : Position × Position => halfKernel s p * ENNReal.ofReal (g (R * ‖p.1‖))
  have hF : Measurable F := by unfold F halfKernel; fun_prop
  have hD : Measurable D := by unfold D; fun_prop
  obtain ⟨U, hU⟩ := dilation T hR
  have h := betaRadialWeight_le_trial (f := f) U
  have hA : (∫⁻ p, weightedCoulombKernel f p ∂U.measure.prod U.measure) =
      q * (2 * ∫⁻ p, F p ∂T.measure.prod T.measure) := by
    rw [hU, Measure.map_prod_map _ _ hD hD, lintegral_map
      (show Measurable (weightedCoulombKernel f) by unfold weightedCoulombKernel f; fun_prop)
      (hD.prodMap hD), ← symmetrize hF, ← lintegral_const_mul _ (show Measurable (fun p => F p + F p.swap) from hF.add (hF.comp measurable_swap))]
    apply lintegral_congr
    intro p
    exact scaled_kernel hs hg hR p.1 p.2
  have hB : (∫⁻ x, weightedMoment f x ∂U.measure) =
      q * modulated T.measure (radialMomentWeight s) (fun x => ‖x‖) g t := by
    unfold modulated
    rw [hU, lintegral_map (show Measurable (weightedMoment f) by unfold weightedMoment f; fun_prop)
      hD, ← lintegral_const_mul _ (by unfold radialMomentWeight; fun_prop)]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (‖R • x‖ ^ (s - 1) * g ‖R • x‖) = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg x),
      mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [hA, hB, ENNReal.mul_div_mul_left _ _
    (show q ≠ 0 from (ENNReal.ofReal_pos.mpr (by positivity)).ne') ENNReal.ofReal_ne_top] at h
  exact ENNReal.mul_le_of_le_div h


/-- A bounded positive modulation cannot increase the optimal power quotient. -/
theorem nonPowerWeight_reduction {s c C : ℝ} (hs : 1 ≤ s) (hc : 0 < c)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bounds : ∀ r : ℝ, 0 < r → c ≤ g r ∧ g r ≤ C) :
    betaRadialWeight (fun r => r ^ (s - 1) * g r) s ≤ beta3D s := by
  apply le_iInf
  intro T
  let _ := T.probability
  unfold CoulombTrial.quotient
  rw [energy_eq]
  by_cases hf : (∫⁻ p, halfKernel s p ∂T.measure.prod T.measure) = ∞
  · rw [hf, ENNReal.mul_top (by norm_num), ENNReal.top_div_of_ne_top T.moment_finite]
    exact le_top
  let β := betaRadialWeight (fun r => r ^ (s - 1) * g r) s
  have hB := average_limit (μ := T.measure) (w := radialMomentWeight s)
    (r := fun x => ‖x‖) (by unfold radialMomentWeight; fun_prop) measurable_norm
    (away_zero T) T.moment_finite hc hg_meas hg_bounds
  have hA := average_limit (μ := T.measure.prod T.measure) (w := halfKernel s)
    (r := fun p => ‖p.1‖) (by unfold halfKernel; fun_prop) (by fun_prop)
    (Measure.quasiMeasurePreserving_fst.ae (away_zero T)) hf hc hg_meas hg_bounds
  apply (ENNReal.le_div_iff_mul_le (Or.inl T.moment_pos.ne') (Or.inl T.moment_finite)).mpr
  apply le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.mul (tendsto_const_nhds (x := β)) (Or.inr T.moment_finite)
      hB (Or.inl T.moment_pos.ne'))
    (ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2 : ℝ≥0∞))) (Or.inr hf)
      hA (Or.inr (by norm_num)))
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [mul_left_comm, mul_left_comm (2 : ℝ≥0∞)]
  apply mul_le_mul_right
  refine (lintegral_const_mul_le _ _).trans ?_
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono fun t => pointwise_bound hs T hg_meas
    (fun r hr => hc.le.trans (hg_bounds r hr).1) t

/-- The universal ceiling also holds for bounded positive radial modulations. -/
theorem nonPowerWeight_le_ceiling {s c C : ℝ} (hs : 1 ≤ s) (hc : 0 < c)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bounds : ∀ r : ℝ, 0 < r → c ≤ g r ∧ g r ≤ C) :
    betaRadialWeight (fun r => r ^ (s - 1) * g r) s ≤ 4769 / 5000 :=
  (nonPowerWeight_reduction hs hc hg_meas hg_bounds).trans (variational_ceiling_bound s hs)

/-- The certified uniform ceiling extends to bounded positive radial modulations. -/
theorem nonPowerWeight_le_certified_ceiling {s c C : ℝ} (hs : 1 ≤ s) (hc : 0 < c)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bounds : ∀ r : ℝ, 0 < r → c ≤ g r ∧ g r ≤ C) :
    betaRadialWeight (fun r => r ^ (s - 1) * g r) s ≤ 9513 / 10000 :=
  (nonPowerWeight_reduction hs hc hg_meas hg_bounds).trans (variational_ceiling_sharp s hs)

end

end W4Ionization.Obstructions
