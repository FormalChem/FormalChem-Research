module

public import FormalChemResearch.UniversalIonization.Screening.LegendreSphere
public import FormalChemResearch.UniversalIonization.Screening.VariationalCeiling
public import FormalChemResearch.UniversalIonization.Screening.PolarShell

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open MeasureTheory Polynomial
open scoped InnerProductSpace ENNReal

theorem sphereLaw_coord_Icc : ∀ᵐ x ∂sphereLaw, x 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [sphereLaw_unit] with x hx
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow, Fin.sum_univ_three] at h
  have hsq : (x 2)^2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact abs_le.mp (by nlinarith [sq_abs (x 2), abs_nonneg (x 2)])

theorem sphereLaw_integrable_cont (f : Position → ℝ) (hf : Continuous f) :
    Integrable f sphereLaw := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Position) 1).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const (μ := sphereLaw) M).mono' hf.aestronglyMeasurable ?_
  filter_upwards [sphereLaw_unit] with x hx
  exact hM x (by simpa [Metric.mem_sphere] using hx)

/-- Extend Funk–Hecke zonal projection on S² from polynomials to all continuous functions. -/
theorem sphereLaw_zonal_legendre_continuous (g : ℝ → ℝ) (hg : Continuous g) (l : ℕ)
    {v : Position} (hv : ‖v‖ = 1) :
    ∫ x, g (x 2) * legendre l ⟪v, x⟫_ℝ ∂sphereLaw =
      legendre l (v 2) * ∫ x, g (x 2) * legendre l (x 2) ∂sphereLaw := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn (ε / 2)
    (by linarith)
  have c2 : Continuous (fun x : Position => x 2) :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  have hint_g1 : Integrable (fun x : Position => g (x 2) * legendre l ⟪v, x⟫_ℝ) sphereLaw :=
    sphereLaw_integrable_cont _ ((hg.comp c2).mul
      ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)))
  have hint_p1 : Integrable (fun x : Position => p.eval (x 2) * legendre l ⟪v, x⟫_ℝ) sphereLaw :=
    sphereLaw_integrable_cont _ ((p.continuous.comp c2).mul
      ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)))
  have hint_g2 : Integrable (fun x : Position => g (x 2) * legendre l (x 2)) sphereLaw :=
    sphereLaw_integrable_cont _ ((hg.comp c2).mul ((legendrePoly l).continuous.comp c2))
  have hint_p2 : Integrable (fun x : Position => p.eval (x 2) * legendre l (x 2)) sphereLaw :=
    sphereLaw_integrable_cont _ ((p.continuous.comp c2).mul ((legendrePoly l).continuous.comp c2))
  have h1 : |∫ x, g (x 2) * legendre l ⟪v, x⟫_ℝ ∂sphereLaw -
      ∫ x, p.eval (x 2) * legendre l ⟪v, x⟫_ℝ ∂sphereLaw| ≤ ε / 2 := by
    rw [← integral_sub hint_g1 hint_p1]
    calc |∫ x, (g (x 2) * legendre l ⟪v, x⟫_ℝ - p.eval (x 2) * legendre l ⟪v, x⟫_ℝ) ∂sphereLaw|
        ≤ ∫ x, |g (x 2) * legendre l ⟪v, x⟫_ℝ - p.eval (x 2) * legendre l ⟪v, x⟫_ℝ| ∂sphereLaw :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : Position, (ε / 2) ∂sphereLaw := by
          apply integral_mono_ae (hint_g1.sub hint_p1).abs (integrable_const _)
          filter_upwards [sphereLaw_unit, sphereLaw_coord_Icc] with x hx hx2
          change |g (x 2) * legendre l ⟪v, x⟫_ℝ - p.eval (x 2) * legendre l ⟪v, x⟫_ℝ| ≤ ε / 2
          rw [← sub_mul, abs_mul]
          have hdot : |⟪v, x⟫_ℝ| ≤ 1 := by simpa [hv, hx] using abs_real_inner_le_norm v x
          have hP : |legendre l ⟪v, x⟫_ℝ| ≤ 1 := abs_legendre_le_one l hdot
          have hgp : |g (x 2) - p.eval (x 2)| ≤ ε / 2 := by
            rw [abs_sub_comm]; exact (hp (x 2) hx2).le
          exact (mul_le_mul hgp hP (abs_nonneg _) (by linarith)).trans (by linarith)
      _ = ε / 2 := by simp
  have hv2 : |v 2| ≤ 1 := by
    have hsq := EuclideanSpace.real_norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_three] at hsq
    have : (v 2)^2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
  have hPv2 : |legendre l (v 2)| ≤ 1 := abs_legendre_le_one l hv2
  have h2 : |legendre l (v 2) * (∫ x, g (x 2) * legendre l (x 2) ∂sphereLaw) -
      legendre l (v 2) * (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw)| ≤ ε / 2 := by
    rw [← mul_sub, abs_mul, ← integral_sub hint_g2 hint_p2]
    have hinner : |∫ x, (g (x 2) * legendre l (x 2) - p.eval (x 2) * legendre l (x 2)) ∂sphereLaw| ≤ ε / 2 := by
      calc |∫ x, (g (x 2) * legendre l (x 2) - p.eval (x 2) * legendre l (x 2)) ∂sphereLaw|
          ≤ ∫ x, |g (x 2) * legendre l (x 2) - p.eval (x 2) * legendre l (x 2)| ∂sphereLaw :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Position, (ε / 2) ∂sphereLaw := by
            apply integral_mono_ae (hint_g2.sub hint_p2).abs (integrable_const _)
            filter_upwards [sphereLaw_coord_Icc] with x hx2
            change |g (x 2) * legendre l (x 2) - p.eval (x 2) * legendre l (x 2)| ≤ ε / 2
            rw [← sub_mul, abs_mul]
            have hP : |legendre l (x 2)| ≤ 1 := abs_legendre_le_one l (abs_le.mpr hx2)
            have hgp : |g (x 2) - p.eval (x 2)| ≤ ε / 2 := by
              rw [abs_sub_comm]; exact (hp (x 2) hx2).le
            exact (mul_le_mul hgp hP (abs_nonneg _) (by linarith)).trans (by linarith)
        _ = ε / 2 := by simp
    exact (mul_le_mul hPv2 hinner (abs_nonneg _) zero_le_one).trans (by linarith)
  rw [Real.dist_eq]
  have hp_eq := sphereLaw_zonal_legendre p l hv
  have htri := abs_sub_le (∫ x, g (x 2) * legendre l ⟪v, x⟫_ℝ ∂sphereLaw)
    (∫ x, p.eval (x 2) * legendre l ⟪v, x⟫_ℝ ∂sphereLaw)
    (legendre l (v 2) * ∫ x, g (x 2) * legendre l (x 2) ∂sphereLaw)
  rw [hp_eq, abs_sub_comm (legendre l (v 2) * ∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) _] at htri
  rw [hp_eq] at h1
  linarith

private theorem legendre_trig_decay (l : ℕ) :
    ∃ C ≥ 0, ∀ ρ : ℝ, 0 < ρ →
      |∫ t in (-1:ℝ)..1, legendre l t * Real.cos (ρ * t)| ≤ C / ρ ∧
      |∫ t in (-1:ℝ)..1, legendre l t * Real.sin (ρ * t)| ≤ C / ρ := by
  let P := legendrePoly l
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    P.derivative.continuous.continuousOn
  let C : ℝ := 2 + 2 * |M|
  refine ⟨C, by dsimp [C]; positivity, fun ρ hρ => ?_⟩
  have hP1 : |P.eval 1| ≤ 1 := by simpa [P, legendre] using abs_legendre_le_one l (by norm_num : |(1:ℝ)| ≤ 1)
  have hPm1 : |P.eval (-1)| ≤ 1 := by simpa [P, legendre] using abs_legendre_le_one l (by norm_num : |(-1:ℝ)| ≤ 1)
  constructor
  · -- Integrate P(t) * cos(ρ t) by parts using antiderivative sin(ρ t) / ρ
    have hderiv (t : ℝ) : HasDerivAt (fun x => Real.sin (ρ * x) / ρ) (Real.cos (ρ * t)) t := by
      have h1 : HasDerivAt (fun x => ρ * x) ρ t := by simpa using (hasDerivAt_id t).const_mul ρ
      have h2 : HasDerivAt (fun x => Real.sin (ρ * x)) (Real.cos (ρ * t) * ρ) t :=
        (Real.hasDerivAt_sin (ρ * t)).comp t h1
      simpa [mul_div_cancel_right₀ _ hρ.ne'] using h2.div_const ρ
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-1:ℝ)) (b := 1)
      (u := fun t => P.eval t) (v := fun t => Real.sin (ρ * t) / ρ)
      (u' := fun t => P.derivative.eval t) (v' := fun t => Real.cos (ρ * t))
      P.continuous.continuousOn
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const ρ).continuousOn
      (fun t _ => P.hasDerivAt t) (fun t _ => hderiv t)
      (P.derivative.continuous.intervalIntegrable (-1) 1)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-1) 1)
    change |∫ t in (-1:ℝ)..1, P.eval t * Real.cos (ρ * t)| ≤ C / ρ
    rw [hparts]
    have hb1 : |P.eval 1 * (Real.sin (ρ * 1) / ρ)| ≤ 1 / ρ := by
      rw [abs_mul, abs_div, abs_of_pos hρ]
      exact (mul_le_mul hP1 (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hρ.le)
        (by positivity) zero_le_one).trans (by simp)
    have hb2 : |P.eval (-1) * (Real.sin (ρ * (-1)) / ρ)| ≤ 1 / ρ := by
      rw [abs_mul, abs_div, abs_of_pos hρ]
      exact (mul_le_mul hPm1 (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hρ.le)
        (by positivity) zero_le_one).trans (by simp)
    have hb3 : |∫ t in (-1:ℝ)..1, P.derivative.eval t * (Real.sin (ρ * t) / ρ)| ≤ 2 * |M| / ρ := by
      rw [← Real.norm_eq_abs]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1:ℝ)) (b := 1)
        (C := |M| / ρ) (f := fun t => P.derivative.eval t * (Real.sin (ρ * t) / ρ)) (fun t ht => by
          rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hρ]
          have hd : |P.derivative.eval t| ≤ |M| := (hM t ⟨ht.1.le, ht.2⟩).trans (le_abs_self M)
          exact (mul_le_mul hd (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hρ.le)
            (by positivity) (abs_nonneg M)).trans (by rw [mul_one_div]))
      have hlen : |1 - (-1:ℝ)| = 2 := by norm_num
      rw [hlen] at hle
      linarith [show |M| / ρ * 2 = 2 * |M| / ρ by ring]
    have htri1 := abs_sub (P.eval 1 * (Real.sin (ρ * 1) / ρ) - P.eval (-1) * (Real.sin (ρ * (-1)) / ρ))
      (∫ t in (-1:ℝ)..1, P.derivative.eval t * (Real.sin (ρ * t) / ρ))
    have htri2 := abs_sub (P.eval 1 * (Real.sin (ρ * 1) / ρ)) (P.eval (-1) * (Real.sin (ρ * (-1)) / ρ))
    dsimp [C]
    linarith [show (2 + 2 * |M|) / ρ = 1 / ρ + 1 / ρ + 2 * |M| / ρ by ring]
  · -- Integrate P(t) * sin(ρ t) by parts using antiderivative -cos(ρ t) / ρ
    have hderiv (t : ℝ) : HasDerivAt (fun x => -Real.cos (ρ * x) / ρ) (Real.sin (ρ * t)) t := by
      have h1 : HasDerivAt (fun x => ρ * x) ρ t := by simpa using (hasDerivAt_id t).const_mul ρ
      have h2 : HasDerivAt (fun x => -Real.cos (ρ * x)) (Real.sin (ρ * t) * ρ) t := by
        have h2' := ((Real.hasDerivAt_cos (ρ * t)).comp t h1).neg
        convert h2' using 1
        · funext x; rfl
        · ring
      simpa [mul_div_cancel_right₀ _ hρ.ne'] using h2.div_const ρ
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-1:ℝ)) (b := 1)
      (u := fun t => P.eval t) (v := fun t => -Real.cos (ρ * t) / ρ)
      (u' := fun t => P.derivative.eval t) (v' := fun t => Real.sin (ρ * t))
      P.continuous.continuousOn
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg).div_const ρ).continuousOn
      (fun t _ => P.hasDerivAt t) (fun t _ => hderiv t)
      (P.derivative.continuous.intervalIntegrable (-1) 1)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable (-1) 1)
    change |∫ t in (-1:ℝ)..1, P.eval t * Real.sin (ρ * t)| ≤ C / ρ
    rw [hparts]
    have hb1 : |P.eval 1 * (-Real.cos (ρ * 1) / ρ)| ≤ 1 / ρ := by
      rw [abs_mul, abs_div, abs_neg, abs_of_pos hρ]
      exact (mul_le_mul hP1 (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hρ.le)
        (by positivity) zero_le_one).trans (by simp)
    have hb2 : |P.eval (-1) * (-Real.cos (ρ * (-1)) / ρ)| ≤ 1 / ρ := by
      rw [abs_mul, abs_div, abs_neg, abs_of_pos hρ]
      exact (mul_le_mul hPm1 (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hρ.le)
        (by positivity) zero_le_one).trans (by simp)
    have hb3 : |∫ t in (-1:ℝ)..1, P.derivative.eval t * (-Real.cos (ρ * t) / ρ)| ≤ 2 * |M| / ρ := by
      rw [← Real.norm_eq_abs]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1:ℝ)) (b := 1)
        (C := |M| / ρ) (f := fun t => P.derivative.eval t * (-Real.cos (ρ * t) / ρ)) (fun t ht => by
          rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos hρ]
          have hd : |P.derivative.eval t| ≤ |M| := (hM t ⟨ht.1.le, ht.2⟩).trans (le_abs_self M)
          exact (mul_le_mul hd (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hρ.le)
            (by positivity) (abs_nonneg M)).trans (by rw [mul_one_div]))
      have hlen : |1 - (-1:ℝ)| = 2 := by norm_num
      rw [hlen] at hle
      linarith [show |M| / ρ * 2 = 2 * |M| / ρ by ring]
    have htri1 := abs_sub (P.eval 1 * (-Real.cos (ρ * 1) / ρ) - P.eval (-1) * (-Real.cos (ρ * (-1)) / ρ))
      (∫ t in (-1:ℝ)..1, P.derivative.eval t * (-Real.cos (ρ * t) / ρ))
    have htri2 := abs_sub (P.eval 1 * (-Real.cos (ρ * 1) / ρ)) (P.eval (-1) * (-Real.cos (ρ * (-1)) / ρ))
    dsimp [C]
    linarith [show (2 + 2 * |M|) / ρ = 1 / ρ + 1 / ρ + 2 * |M| / ρ by ring]

private theorem sphereLaw_legendre_fourier_decay (l : ℕ) :
    ∃ C ≥ 0, ∀ k : Position,
      ‖∫ x, (legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) ∂sphereLaw‖ ≤
        C / (1 + ‖k‖) := by
  obtain ⟨C0, hC0, hdec⟩ := legendre_trig_decay l
  let C : ℝ := max 2 (2 * C0)
  refine ⟨C, by dsimp [C]; positivity, fun k => ?_⟩
  by_cases hk : ‖k‖ ≤ 1
  · have hbound : ‖∫ x, (legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) ∂sphereLaw‖ ≤ 1 := by
      have hint : Integrable (fun x : Position =>
          (legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) sphereLaw := by
        have hc : Continuous (fun x : Position =>
            (legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
          have c2 : Continuous (fun x : Position => x 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
          exact (Complex.continuous_ofReal.comp ((legendrePoly l).continuous.comp c2)).mul
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
        refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable ?_
        filter_upwards [sphereLaw_coord_Icc] with x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact abs_legendre_le_one l (abs_le.mpr hx)
      calc ‖∫ x, (legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) ∂sphereLaw‖
          ≤ ∫ x, ‖(legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ ∂sphereLaw :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Position, (1 : ℝ) ∂sphereLaw := by
            apply integral_mono_ae hint.norm (integrable_const _)
            filter_upwards [sphereLaw_coord_Icc] with x hx
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact abs_legendre_le_one l (abs_le.mpr hx)
        _ = 1 := by simp
    have h1 : 1 ≤ C / (1 + ‖k‖) := by
      rw [le_div_iff₀ (by positivity)]
      have hC2 : 2 ≤ C := le_max_left _ _
      linarith
    exact hbound.trans h1
  · push Not at hk
    have hρ : 0 < ‖k‖ := by linarith
    let v : Position := ‖k‖⁻¹ • k
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hρ.ne']
    let e2 : Position := PiLp.single 2 2 1
    have he2 : ‖e2‖ = 1 := by simp [e2]
    let U := (ℝ ∙ (e2 - v))ᗮ.reflection
    have hUv : U e2 = v := Submodule.reflection_sub (by rw [he2, hv])
    let w : Position := U.symm e2
    have hw : ‖w‖ = 1 := by simp [w, he2]
    have hrot_int :
        ∫ x, (legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) ∂sphereLaw =
        ∫ x, (legendre l ⟪w, x⟫_ℝ : ℂ) * Complex.exp (Complex.I * ((‖k‖ * x 2 : ℝ) : ℂ)) ∂sphereLaw := by
      have hc : Continuous (fun y : Position =>
          (legendre l (y 2) : ℂ) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))) := by
        have c2 : Continuous (fun y : Position => y 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
        exact (Complex.continuous_ofReal.comp ((legendrePoly l).continuous.comp c2)).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
      conv_lhs => rw [← sphereLaw_isometry U]
      rw [integral_map U.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with x
      have h1 : (U x) 2 = ⟪w, x⟫_ℝ := by
        have : (U x) 2 = ⟪e2, U x⟫_ℝ := by simp [e2, EuclideanSpace.inner_single_left]
        rw [this, show e2 = U w by simp [w], U.inner_map_map]
      have h2 : ⟪k, U x⟫_ℝ = ‖k‖ * x 2 := by
        have hk_eq : k = ‖k‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hρ.ne']
        calc ⟪k, U x⟫_ℝ = ⟪‖k‖ • v, U x⟫_ℝ := by conv_lhs => rw [hk_eq]
          _ = ‖k‖ * ⟪U e2, U x⟫_ℝ := by rw [real_inner_smul_left, ← hUv]
          _ = ‖k‖ * ⟪e2, x⟫_ℝ := by rw [U.inner_map_map]
          _ = ‖k‖ * x 2 := by simp [e2, EuclideanSpace.inner_single_left]
      rw [h1, h2]
    rw [hrot_int]
    -- Split into real and imaginary parts
    have hexp_split (x : Position) :
        (legendre l ⟪w, x⟫_ℝ : ℂ) * Complex.exp (Complex.I * ((‖k‖ * x 2 : ℝ) : ℂ)) =
        ((legendre l ⟪w, x⟫_ℝ * Real.cos (‖k‖ * x 2) : ℝ) : ℂ) +
          Complex.I * ((legendre l ⟪w, x⟫_ℝ * Real.sin (‖k‖ * x 2) : ℝ) : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      push_cast
      ring
    simp_rw [hexp_split]
    have c2 : Continuous (fun x : Position => x 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
    have hre_int : Integrable (fun x : Position => legendre l ⟪w, x⟫_ℝ * Real.cos (‖k‖ * x 2)) sphereLaw :=
      sphereLaw_integrable_cont _ (((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul c2)))
    have him_int : Integrable (fun x : Position => legendre l ⟪w, x⟫_ℝ * Real.sin (‖k‖ * x 2)) sphereLaw :=
      sphereLaw_integrable_cont _ (((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul c2)))
    have hre_c : Integrable (fun x : Position => ((legendre l ⟪w, x⟫_ℝ * Real.cos (‖k‖ * x 2) : ℝ) : ℂ)) sphereLaw :=
      hre_int.ofReal
    have him_c : Integrable (fun x : Position => Complex.I * ((legendre l ⟪w, x⟫_ℝ * Real.sin (‖k‖ * x 2) : ℝ) : ℂ)) sphereLaw :=
      him_int.ofReal.const_mul Complex.I
    rw [integral_add hre_c him_c, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    have hre_val : ∫ x, legendre l ⟪w, x⟫_ℝ * Real.cos (‖k‖ * x 2) ∂sphereLaw =
        legendre l (w 2) * ((1/2 : ℝ) * ∫ t in (-1:ℝ)..1, legendre l t * Real.cos (‖k‖ * t)) := by
      have hcomm : (fun x : Position => legendre l ⟪w, x⟫_ℝ * Real.cos (‖k‖ * x 2)) =
          fun x => Real.cos (‖k‖ * x 2) * legendre l ⟪w, x⟫_ℝ := by funext x; ring
      rw [hcomm, sphereLaw_zonal_legendre_continuous (fun t => Real.cos (‖k‖ * t))
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)) l hw,
        sphereLaw_continuous (fun t => Real.cos (‖k‖ * t) * legendre l t)
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (legendrePoly l).continuous)]
      congr 2; apply intervalIntegral.integral_congr; intro t _; ring
    have him_val : ∫ x, legendre l ⟪w, x⟫_ℝ * Real.sin (‖k‖ * x 2) ∂sphereLaw =
        legendre l (w 2) * ((1/2 : ℝ) * ∫ t in (-1:ℝ)..1, legendre l t * Real.sin (‖k‖ * t)) := by
      have hcomm : (fun x : Position => legendre l ⟪w, x⟫_ℝ * Real.sin (‖k‖ * x 2)) =
          fun x => Real.sin (‖k‖ * x 2) * legendre l ⟪w, x⟫_ℝ := by funext x; ring
      rw [hcomm, sphereLaw_zonal_legendre_continuous (fun t => Real.sin (‖k‖ * t))
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)) l hw,
        sphereLaw_continuous (fun t => Real.sin (‖k‖ * t) * legendre l t)
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul (legendrePoly l).continuous)]
      congr 2; apply intervalIntegral.integral_congr; intro t _; ring
    have hw2 : |w 2| ≤ 1 := by
      have hsq := EuclideanSpace.real_norm_sq_eq w
      rw [hw, one_pow, Fin.sum_univ_three] at hsq
      have : (w 2)^2 ≤ 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      nlinarith [sq_abs (w 2), abs_nonneg (w 2)]
    have hPw : |legendre l (w 2)| ≤ 1 := abs_legendre_le_one l hw2
    obtain ⟨hcos_b, hsin_b⟩ := hdec ‖k‖ hρ
    have hre_le : |∫ x, legendre l ⟪w, x⟫_ℝ * Real.cos (‖k‖ * x 2) ∂sphereLaw| ≤ (1/2 : ℝ) * (C0 / ‖k‖) := by
      rw [hre_val, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      exact (mul_le_mul hPw (mul_le_mul_of_nonneg_left hcos_b (by norm_num))
        (by positivity) zero_le_one).trans (by rw [one_mul])
    have him_le : |∫ x, legendre l ⟪w, x⟫_ℝ * Real.sin (‖k‖ * x 2) ∂sphereLaw| ≤ (1/2 : ℝ) * (C0 / ‖k‖) := by
      rw [him_val, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      exact (mul_le_mul hPw (mul_le_mul_of_nonneg_left hsin_b (by norm_num))
        (by positivity) zero_le_one).trans (by rw [one_mul])
    have hnorm_le : ‖((∫ x, legendre l ⟪w, x⟫_ℝ * Real.cos (‖k‖ * x 2) ∂sphereLaw : ℝ) : ℂ) +
        Complex.I * ((∫ x, legendre l ⟪w, x⟫_ℝ * Real.sin (‖k‖ * x 2) ∂sphereLaw : ℝ) : ℂ)‖ ≤
        C0 / ‖k‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    have hstep : C0 / ‖k‖ ≤ C / (1 + ‖k‖) := by
      rw [div_le_div_iff₀ hρ (by positivity)]
      have hC_ge : 2 * C0 ≤ C := le_max_right _ _
      nlinarith [hk, hC0]
    exact hnorm_le.trans hstep

/-- Every polynomial angular density on S² has O(1/(1 + ‖k‖)) Fourier decay. -/
theorem sphereLaw_poly_fourier_decay (p : ℝ[X]) :
    ∃ C ≥ 0, ∀ k : Position,
      ‖∫ x, ((p.eval (x 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) ∂sphereLaw‖ ≤
        C / (1 + ‖k‖) := by
  obtain ⟨c, hc⟩ := poly_legendre_expansion p.natDegree p le_rfl
  choose C_l hC_l_nn hC_l using sphereLaw_legendre_fourier_decay
  let C : ℝ := ∑ l ∈ Finset.range (p.natDegree + 1), |c l| * C_l l
  refine ⟨C, Finset.sum_nonneg (fun l _ => mul_nonneg (abs_nonneg _) (hC_l_nn l)), fun k => ?_⟩
  have hexp (x : Position) :
      ((p.eval (x 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      ∑ l ∈ Finset.range (p.natDegree + 1),
        (c l : ℂ) * ((legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
    conv_lhs => rw [hc]
    rw [eval_finsetSum, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro l _
    simp [legendre, mul_assoc]
  simp_rw [hexp]
  have hint (l : ℕ) : Integrable (fun x : Position =>
      (c l : ℂ) * ((legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))) sphereLaw := by
    have hc_f : Continuous (fun x : Position =>
        (c l : ℂ) * ((legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))) := by
      have c2 : Continuous (fun x : Position => x 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
      exact continuous_const.mul ((Complex.continuous_ofReal.comp ((legendrePoly l).continuous.comp c2)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
    obtain ⟨M, hM⟩ := (isCompact_sphere (0:Position) 1).exists_bound_of_continuousOn hc_f.continuousOn
    refine (integrable_const M).mono' hc_f.aestronglyMeasurable ?_
    filter_upwards [sphereLaw_unit] with x hx
    exact hM x (by simpa [Metric.mem_sphere] using hx)
  rw [integral_finsetSum _ (fun l _ => hint l)]
  calc ‖∑ l ∈ Finset.range (p.natDegree + 1),
        ∫ x, (c l : ℂ) * ((legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) ∂sphereLaw‖
      ≤ ∑ l ∈ Finset.range (p.natDegree + 1),
        ‖∫ x, (c l : ℂ) * ((legendre l (x 2) : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) ∂sphereLaw‖ :=
        norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range (p.natDegree + 1), |c l| * (C_l l / (1 + ‖k‖)) := by
        apply Finset.sum_le_sum
        intro l _
        rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC_l l k) (abs_nonneg _)
    _ = C / (1 + ‖k‖) := by
        dsimp [C]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro l _; ring

/-- The uniform surface measure on S² has no atoms. -/
theorem sphereLaw_singleton_zero (v : Position) : sphereLaw {v} = 0 := by
  by_cases hv : ‖v‖ = 1
  · let e2 : Position := PiLp.single 2 2 1
    have he2 : ‖e2‖ = 1 := by simp [e2]
    let U := (ℝ ∙ (e2 - v))ᗮ.reflection
    have hUv : U e2 = v := Submodule.reflection_sub (by rw [he2, hv])
    have hrot : sphereLaw {v} = sphereLaw {e2} := by
      conv_lhs => rw [← sphereLaw_isometry U]
      rw [Measure.map_apply U.continuous.measurable (measurableSet_singleton v)]
      congr 1; ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; exact U.injective (h.trans hUv.symm)
      · rintro rfl; exact hUv
    rw [hrot]
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    simp only [bot_eq_zero, zero_add]
    let δ : ℝ := min 1 (ε : ℝ)
    have hδpos : 0 < δ := lt_min zero_lt_one (NNReal.coe_pos.mpr hε)
    have hδle : δ ≤ (ε : ℝ) := min_le_right _ _
    let g (t : ℝ) : ℝ := max 0 (1 - (1 - t) / δ)
    have hg_cont : Continuous g :=
      continuous_const.max (continuous_const.sub ((continuous_const.sub continuous_id).div_const δ))
    have hg_nn (t : ℝ) : 0 ≤ g t := le_max_left _ _
    have hg_one : g 1 = 1 := by simp [g]
    have hle_int : sphereLaw {e2} ≤ ENNReal.ofReal (∫ x, g (x 2) ∂sphereLaw) := by
      have hg_int' : Integrable (fun x : Position => g (x 2)) sphereLaw :=
        sphereLaw_integrable_cont (fun x => g (x 2)) (hg_cont.comp ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)))
      rw [ofReal_integral_eq_lintegral_ofReal hg_int' (ae_of_all _ fun x => hg_nn (x 2))]
      calc sphereLaw {e2}
          = ∫⁻ x, ({e2} : Set Position).indicator (fun _ => (1 : ℝ≥0∞)) x ∂sphereLaw := by
            rw [lintegral_indicator (measurableSet_singleton e2), setLIntegral_const, one_mul]
        _ ≤ ∫⁻ x, ENNReal.ofReal (g (x 2)) ∂sphereLaw := by
            apply lintegral_mono
            intro x
            by_cases hx : x = e2
            · subst hx; simp [e2, hg_one]
            · simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]
    have hg_int : ∫ x, g (x 2) ∂sphereLaw ≤ δ := by
      rw [sphereLaw_continuous g hg_cont]
      have hδ1 : -1 ≤ 1 - δ := by have : δ ≤ 1 := min_le_left _ _; linarith
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-1) (1 - δ))
        (hg_cont.intervalIntegrable (μ := volume) (1 - δ) 1)).symm
      rw [hsplit]
      have hleft : ∫ t in (-1:ℝ)..(1 - δ), g t = 0 := by
        have h0 : ∀ t ∈ Set.uIcc (-1:ℝ) (1 - δ), g t = 0 := by
          intro t ht
          rw [Set.uIcc_of_le hδ1] at ht
          dsimp [g]
          apply max_eq_left
          have h1 : δ ≤ 1 - t := by linarith [ht.2]
          have h2 : 1 ≤ (1 - t) / δ := (one_le_div hδpos).mpr h1
          linarith
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
      have hright : ∫ t in (1 - δ)..1, g t ≤ δ := by
        have hle : ∫ t in (1 - δ)..1, g t ≤ ∫ _ in (1 - δ)..1, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)
          intro t ht
          dsimp [g]
          apply max_le zero_le_one
          have h1 : 0 ≤ (1 - t) / δ := div_nonneg (by linarith [ht.2]) hδpos.le
          linarith
        have hconst : ∫ _ in (1 - δ)..1, (1 : ℝ) = δ := by simp
        linarith
      rw [hleft, zero_add]
      linarith
    exact hle_int.trans ((ENNReal.ofReal_le_ofReal (hg_int.trans hδle)).trans (by simp))
  · have hsub : ({v} : Set Position) ⊆ {x : Position | ‖x‖ ≠ 1} := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact hv
    have h0 : sphereLaw {x : Position | ‖x‖ ≠ 1} = 0 := by
      simpa [ae_iff] using sphereLaw_unit
    exact measure_mono_null hsub h0

theorem sphereLaw_prod_dist_pos (r t : ℝ) (_hr : 0 < r) (ht : 0 < t) :
    ∀ᵐ p ∂(sphereLaw.prod sphereLaw), r • p.1 ≠ t • p.2 := by
  have hm1 : Measurable (fun p : Position × Position => r • p.1) := measurable_fst.const_smul r
  have hm2 : Measurable (fun p : Position × Position => t • p.2) := measurable_snd.const_smul t
  have hm : MeasurableSet {p : Position × Position | r • p.1 = t • p.2} :=
    measurableSet_eq_fun hm1 hm2
  rw [ae_iff]
  have hcompl : {p : Position × Position | ¬r • p.1 ≠ t • p.2} =
      {p : Position × Position | r • p.1 = t • p.2} := by ext p; simp
  rw [hcompl, Measure.prod_apply hm]
  have hzero : ∀ x : Position, sphereLaw {y : Position | r • x = t • y} = 0 := by
    intro x
    have hpre : {y : Position | r • x = t • y} = {(t⁻¹ * r) • x} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        have h' := congrArg (fun z : Position => t⁻¹ • z) h
        simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h'
        exact h'.symm
      · rintro rfl
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [hpre]
    exact sphereLaw_singleton_zero _
  simp [hzero]

end AtomicIonization.Universal
