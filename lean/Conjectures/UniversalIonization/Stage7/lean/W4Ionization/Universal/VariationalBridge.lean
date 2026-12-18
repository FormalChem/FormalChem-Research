import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.LegendreSphere
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.VariationalCeiling
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.PolarShell

namespace W4Ionization.Universal

open MeasureTheory Polynomial
open scoped InnerProductSpace ENNReal

private theorem sphereLaw_coord_Icc : ∀ᵐ x ∂sphereLaw, x 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [sphereLaw_unit] with x hx
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow, Fin.sum_univ_three] at h
  have hsq : (x 2)^2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact abs_le.mp (by nlinarith [sq_abs (x 2), abs_nonneg (x 2)])

private theorem sphereLaw_integrable_cont (f : Position → ℝ) (hf : Continuous f) :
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

private theorem sphereLaw_prod_dist_pos (r t : ℝ) (_hr : 0 < r) (ht : 0 < t) :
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

/-- Exact Legendre multipole upper bound (in fact equality) and nonnegativity for the
    Coulomb interaction between two concentric spheres with nonnegative polynomial densities. -/
theorem shell_coulomb_pair_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {p q : ℝ[X]} (hp : ∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval a)
    (hq : ∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ q.eval a)
    {N : ℕ} (hpN : p.natDegree ≤ N) :
    (0 ≤ ∑ l ∈ Finset.range (N + 1),
      ((min r t)^l / (max r t)^(l + 1)) *
        (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
        (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw)) ∧
    (∫⁻ yz : Position × Position,
      ENNReal.ofReal (p.eval (yz.1 2) * q.eval (yz.2 2)) / ENNReal.ofReal (dist (r • yz.1) (t • yz.2))
      ∂(sphereLaw.prod sphereLaw) ≤
    ENNReal.ofReal (∑ l ∈ Finset.range (N + 1),
      ((min r t)^l / (max r t)^(l + 1)) *
        (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
        (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw))) := by
  let qrt : ℝ := min r t / max r t
  have hmax_pos : 0 < max r t := lt_of_lt_of_le hr (le_max_left _ _)
  have hmin_pos : 0 < min r t := lt_min hr ht
  have hqrt0 : 0 < qrt := div_pos hmin_pos hmax_pos
  have hqrt1 : qrt ≤ 1 := (div_le_one hmax_pos).mpr min_le_max
  let zn (n : ℕ) : ℝ := 1 - 1 / ((n:ℝ) + 2)
  have hzn0 (n : ℕ) : 0 < zn n := by
    have : 1 / ((n:ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [zn]; linarith
  have hzn1 (n : ℕ) : zn n < 1 := by
    have : 0 < 1 / ((n:ℝ) + 2) := by positivity
    dsimp [zn]; linarith
  -- Abel-damped integrand for each n
  let fn (n : ℕ) (yz : Position × Position) : ℝ :=
    p.eval (yz.1 2) * q.eval (yz.2 2) /
      (max r t * Real.sqrt (1 - 2 * (zn n * qrt) * ⟪yz.1, yz.2⟫_ℝ + (zn n * qrt)^2))
  have hfn_eval (n : ℕ) :
      ∫ yz, fn n yz ∂(sphereLaw.prod sphereLaw) =
      ∑ l ∈ Finset.range (N + 1),
        (zn n)^l * ((min r t)^l / (max r t)^(l + 1)) *
          (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
          (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw) := by
    let term (l : ℕ) (yz : Position × Position) : ℝ :=
      ((zn n * qrt)^l / max r t) * (p.eval (yz.1 2) * q.eval (yz.2 2) * legendre l ⟪yz.1, yz.2⟫_ℝ)
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn p.continuous.continuousOn
    obtain ⟨Mq, hMq⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn q.continuous.continuousOn
    let B : ℝ := (|Mp| * |Mq|) / max r t
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hae_sphere : ∀ᵐ yz ∂(sphereLaw.prod sphereLaw),
        ‖yz.1‖ = 1 ∧ ‖yz.2‖ = 1 ∧ yz.1 2 ∈ Set.Icc (-1:ℝ) 1 ∧ yz.2 2 ∈ Set.Icc (-1:ℝ) 1 := by
      have h1 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_unit
      have h2 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_unit
      have h3 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
      have h4 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
      filter_upwards [h1, h2, h3, h4] with yz h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hterm_cont (l : ℕ) : Continuous (term l) := by
      have c1 : Continuous (fun yz : Position × Position => yz.1 2) :=
        ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst
      have c2 : Continuous (fun yz : Position × Position => yz.2 2) :=
        ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd
      exact continuous_const.mul (((p.continuous.comp c1).mul (q.continuous.comp c2)).mul
        ((legendrePoly l).continuous.comp (continuous_fst.inner continuous_snd)))
    have hterm_bound (l : ℕ) : ∀ᵐ yz ∂(sphereLaw.prod sphereLaw),
        ‖term l yz‖ ≤ (zn n)^l * B := by
      filter_upwards [hae_sphere] with yz ⟨h1, h2, h3, h4⟩
      rw [Real.norm_eq_abs]
      dsimp [term, B]
      rw [abs_mul, abs_div, abs_pow, abs_of_pos hmax_pos, abs_of_pos (mul_pos (hzn0 n) hqrt0),
        abs_mul, abs_mul]
      have hdot : |⟪yz.1, yz.2⟫_ℝ| ≤ 1 := by simpa [h1, h2] using abs_real_inner_le_norm yz.1 yz.2
      have hP : |legendre l ⟪yz.1, yz.2⟫_ℝ| ≤ 1 := abs_legendre_le_one l hdot
      have hp_b : |p.eval (yz.1 2)| ≤ |Mp| := (hMp _ h3).trans (le_abs_self Mp)
      have hq_b : |q.eval (yz.2 2)| ≤ |Mq| := (hMq _ h4).trans (le_abs_self Mq)
      have hpow_le : (zn n * qrt)^l ≤ (zn n)^l := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (pow_nonneg (hzn0 n).le l) (pow_le_one₀ hqrt0.le hqrt1)
      have hprod_le : |p.eval (yz.1 2)| * |q.eval (yz.2 2)| * |legendre l ⟪yz.1, yz.2⟫_ℝ| ≤ |Mp| * |Mq| := by
        calc |p.eval (yz.1 2)| * |q.eval (yz.2 2)| * |legendre l ⟪yz.1, yz.2⟫_ℝ|
            ≤ |Mp| * |Mq| * 1 := by gcongr
          _ = |Mp| * |Mq| := mul_one _
      calc (zn n * qrt)^l / max r t * (|p.eval (yz.1 2)| * |q.eval (yz.2 2)| * |legendre l ⟪yz.1, yz.2⟫_ℝ|)
          ≤ (zn n)^l / max r t * (|Mp| * |Mq|) := by
            have hzn_nn : 0 ≤ (zn n)^l / max r t := div_nonneg (pow_nonneg (hzn0 n).le l) hmax_pos.le
            gcongr
        _ = (zn n)^l * (|Mp| * |Mq| / max r t) := by ring
    have hsum_int : HasSum (fun l : ℕ => ∫ yz, term l yz ∂(sphereLaw.prod sphereLaw))
        (∫ yz, fn n yz ∂(sphereLaw.prod sphereLaw)) := by
      apply hasSum_integral_of_dominated_convergence (bound := fun l _ => (zn n)^l * B)
      · intro l; exact (hterm_cont l).aestronglyMeasurable
      · exact hterm_bound
      · exact ae_of_all _ fun _ => (summable_geometric_of_lt_one (hzn0 n).le (hzn1 n)).mul_right B
      · exact integrable_const _
      · filter_upwards [hae_sphere] with yz ⟨h1, h2, _, _⟩
        have hdot : |⟪yz.1, yz.2⟫_ℝ| ≤ 1 := by simpa [h1, h2] using abs_real_inner_le_norm yz.1 yz.2
        have hzq : |zn n * qrt| < 1 := by
          rw [abs_of_pos (mul_pos (hzn0 n) hqrt0)]
          exact (mul_le_of_le_one_right (hzn0 n).le hqrt1).trans_lt (hzn1 n)
        have hgen := (hasSum_legendre_generating hzq hdot).mul_left
          (p.eval (yz.1 2) * q.eval (yz.2 2) / max r t)
        convert hgen using 1
        · funext l; dsimp [term]; ring
        · dsimp [fn]; ring
    have hterm_val (l : ℕ) :
        ∫ yz, term l yz ∂(sphereLaw.prod sphereLaw) =
        (zn n)^l * ((min r t)^l / (max r t)^(l + 1)) *
          (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
          (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw) := by
      have hint_term : Integrable (term l) (sphereLaw.prod sphereLaw) :=
        (integrable_const ((zn n)^l * B)).mono' (hterm_cont l).aestronglyMeasurable (hterm_bound l)
      rw [integral_prod_symm _ hint_term]
      have hinner : ∀ᵐ y ∂sphereLaw,
          (∫ x, term l (x, y) ∂sphereLaw) =
          ((zn n * qrt)^l / max r t) * (q.eval (y 2) * legendre l (y 2)) *
            (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) := by
        filter_upwards [sphereLaw_unit] with y hy
        have hre : (fun x : Position => term l (x, y)) =
            fun x => (((zn n * qrt)^l / max r t) * q.eval (y 2)) *
              (p.eval (x 2) * legendre l ⟪y, x⟫_ℝ) := by
          funext x; dsimp [term]; rw [real_inner_comm x y]; ring
        rw [hre, integral_const_mul, sphereLaw_zonal_legendre p l hy]
        ring
      rw [integral_congr_ae hinner, integral_mul_const, integral_const_mul]
      dsimp [qrt]
      rw [mul_pow, div_pow, pow_succ]
      ring
    have hterm_zero (l : ℕ) (hl : N < l) : ∫ yz, term l yz ∂(sphereLaw.prod sphereLaw) = 0 := by
      rw [hterm_val l]
      have hp0 : ∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw = 0 := by
        have hre : (fun x : Position => p.eval (x 2) * legendre l (x 2)) =
            fun x => (p * legendrePoly l).eval (x 2) := by funext x; simp [legendre]
        rw [hre, sphereLaw_eval_poly]
        have h0 : ∫ a in (-1:ℝ)..1, (p * legendrePoly l).eval a = 0 := by
          simpa only [eval_mul, legendre] using legendre_orthog_lt l p (lt_of_le_of_lt hpN hl)
        rw [h0, mul_zero]
      rw [hp0, mul_zero, zero_mul]
    rw [← hsum_int.tsum_eq, tsum_eq_sum (s := Finset.range (N + 1)) (fun l hl =>
      hterm_zero l (by simp only [Finset.mem_range, not_lt] at hl; omega))]
    apply Finset.sum_congr rfl
    intro l _; exact hterm_val l
  -- Apply Fatou's lemma as n → ∞
  have hfatou :
      ∫⁻ yz, ENNReal.ofReal (p.eval (yz.1 2) * q.eval (yz.2 2)) /
          ENNReal.ofReal (dist (r • yz.1) (t • yz.2)) ∂(sphereLaw.prod sphereLaw) ≤
      Filter.liminf (fun n => ∫⁻ yz, ENNReal.ofReal (fn n yz) ∂(sphereLaw.prod sphereLaw))
        Filter.atTop := by
    have hae_lim : ∀ᵐ yz ∂(sphereLaw.prod sphereLaw),
        ENNReal.ofReal (p.eval (yz.1 2) * q.eval (yz.2 2)) /
          ENNReal.ofReal (dist (r • yz.1) (t • yz.2)) =
        Filter.liminf (fun n => ENNReal.ofReal (fn n yz)) Filter.atTop := by
      have h1 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_unit
      have h2 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_unit
      have h3 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
      have h4 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
      filter_upwards [h1, h2, h3, h4, sphereLaw_prod_dist_pos r t hr ht] with yz hu1 hu2 hc1 hc2 hne
      have hdist_pos : 0 < dist (r • yz.1) (t • yz.2) := dist_pos.mpr hne
      have hdist_eq : dist (r • yz.1) (t • yz.2) =
          max r t * Real.sqrt (1 - 2 * qrt * ⟪yz.1, yz.2⟫_ℝ + qrt^2) := by
        have hsq : (dist (r • yz.1) (t • yz.2))^2 =
            (max r t)^2 * (1 - 2 * qrt * ⟪yz.1, yz.2⟫_ℝ + qrt^2) := by
          rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, hu1, hu2, mul_one, mul_one,
            Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ht.le, real_inner_smul_left,
            real_inner_smul_right]
          dsimp [qrt]
          have hprod : min r t * max r t = r * t := min_mul_max r t
          have hsum : (min r t)^2 + (max r t)^2 = r^2 + t^2 := by
            rcases le_total r t with h | h
            · rw [min_eq_left h, max_eq_right h]
            · rw [min_eq_right h, max_eq_left h]; ring
          field_simp
          linear_combination 2 * ⟪yz.1, yz.2⟫_ℝ * hprod - hsum
        have hqnn : 0 ≤ 1 - 2 * qrt * ⟪yz.1, yz.2⟫_ℝ + qrt^2 := by
          have : 0 ≤ (max r t)^2 * (1 - 2 * qrt * ⟪yz.1, yz.2⟫_ℝ + qrt^2) := by
            rw [← hsq]; exact sq_nonneg _
          exact nonneg_of_mul_nonneg_right this (sq_pos_of_pos hmax_pos)
        apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hmax_pos.le (Real.sqrt_nonneg _))).mp
        rw [mul_pow, Real.sq_sqrt hqnn, hsq]
      have hden_pos : 0 < max r t * Real.sqrt (1 - 2 * qrt * ⟪yz.1, yz.2⟫_ℝ + qrt^2) := by
        rwa [← hdist_eq]
      have hztend : Filter.Tendsto zn Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) Filter.atTop (nhds 0) := by
          have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine hc.congr fun n => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        simpa [zn] using tendsto_const_nhds.sub h0
      have hfn_tend : Filter.Tendsto (fun n => fn n yz) Filter.atTop
          (nhds (p.eval (yz.1 2) * q.eval (yz.2 2) / dist (r • yz.1) (t • yz.2))) := by
        rw [hdist_eq]
        have hquad_tend : Filter.Tendsto
            (fun n => 1 - 2 * (zn n * qrt) * ⟪yz.1, yz.2⟫_ℝ + (zn n * qrt)^2)
            Filter.atTop (nhds (1 - 2 * qrt * ⟪yz.1, yz.2⟫_ℝ + qrt^2)) := by
          have hzq : Filter.Tendsto (fun n => zn n * qrt) Filter.atTop (nhds qrt) := by
            simpa using hztend.mul_const qrt
          exact ((tendsto_const_nhds.sub ((hzq.const_mul 2).mul_const _)).add (hzq.pow 2))
        have hsq_tend : Filter.Tendsto
            (fun n => max r t * Real.sqrt (1 - 2 * (zn n * qrt) * ⟪yz.1, yz.2⟫_ℝ + (zn n * qrt)^2))
            Filter.atTop (nhds (max r t * Real.sqrt (1 - 2 * qrt * ⟪yz.1, yz.2⟫_ℝ + qrt^2))) :=
          ((Real.continuous_sqrt.tendsto _).comp hquad_tend).const_mul _
        exact tendsto_const_nhds.div hsq_tend hden_pos.ne'
      have henn_tend : Filter.Tendsto (fun n => ENNReal.ofReal (fn n yz)) Filter.atTop
          (nhds (ENNReal.ofReal (p.eval (yz.1 2) * q.eval (yz.2 2)) /
            ENNReal.ofReal (dist (r • yz.1) (t • yz.2)))) := by
        rw [← ENNReal.ofReal_div_of_pos hdist_pos]
        exact (ENNReal.continuous_ofReal.tendsto _).comp hfn_tend
      exact henn_tend.liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    refine lintegral_liminf_le' (fun n => ?_)
    have hmeas : Measurable (fn n) := by
      unfold fn
      have c1 : Continuous (fun yz : Position × Position => yz.1 2) :=
        ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst
      have c2 : Continuous (fun yz : Position × Position => yz.2 2) :=
        ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd
      have hnum : Continuous (fun yz : Position × Position => p.eval (yz.1 2) * q.eval (yz.2 2)) :=
        (p.continuous.comp c1).mul (q.continuous.comp c2)
      have hden : Continuous (fun yz : Position × Position =>
          max r t * Real.sqrt (1 - 2 * (zn n * qrt) * ⟪yz.1, yz.2⟫_ℝ + (zn n * qrt)^2)) :=
        continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_const.sub (continuous_const.mul (continuous_fst.inner continuous_snd))).add continuous_const))
      exact hnum.measurable.div hden.measurable
    exact (ENNReal.measurable_ofReal.comp hmeas).aemeasurable
  have hfn_lintegral (n : ℕ) :
      ∫⁻ yz, ENNReal.ofReal (fn n yz) ∂(sphereLaw.prod sphereLaw) =
      ENNReal.ofReal (∑ l ∈ Finset.range (N + 1),
        (zn n)^l * ((min r t)^l / (max r t)^(l + 1)) *
          (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
          (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw)) := by
    rw [← hfn_eval n]
    have hfn_nn : ∀ᵐ yz ∂(sphereLaw.prod sphereLaw), 0 ≤ fn n yz := by
      have h3 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
      have h4 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
      filter_upwards [h3, h4] with yz hc1 hc2
      dsimp [fn]
      exact div_nonneg (mul_nonneg (hp _ hc1) (hq _ hc2)) (mul_nonneg hmax_pos.le (Real.sqrt_nonneg _))
    have hfn_int : Integrable (fn n) (sphereLaw.prod sphereLaw) := by
      obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn p.continuous.continuousOn
      obtain ⟨Mq, hMq⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn q.continuous.continuousOn
      have hden_lo : 0 < max r t * (1 - zn n * qrt) :=
        mul_pos hmax_pos (by have := (mul_le_of_le_one_right (hzn0 n).le hqrt1).trans_lt (hzn1 n); linarith)
      have hmeas : Measurable (fn n) := by
        unfold fn
        have c1 : Continuous (fun yz : Position × Position => yz.1 2) :=
          ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst
        have c2 : Continuous (fun yz : Position × Position => yz.2 2) :=
          ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd
        exact ((p.continuous.comp c1).mul (q.continuous.comp c2)).measurable.div
          (continuous_const.mul (Real.continuous_sqrt.comp
            ((continuous_const.sub (continuous_const.mul (continuous_fst.inner continuous_snd))).add continuous_const))).measurable
      refine (integrable_const ((|Mp| * |Mq|) / (max r t * (1 - zn n * qrt)))).mono'
        hmeas.aestronglyMeasurable ?_
      have h1 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_unit
      have h2 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_unit
      have h3 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
      have h4 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
      filter_upwards [h1, h2, h3, h4] with yz hu1 hu2 hc1 hc2
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (hp _ hc1) (hq _ hc2))
        (mul_nonneg hmax_pos.le (Real.sqrt_nonneg _)))]
      have hdot : ⟪yz.1, yz.2⟫_ℝ ≤ 1 := (le_abs_self _).trans (by simpa [hu1, hu2] using abs_real_inner_le_norm yz.1 yz.2)
      have hzq0 : 0 ≤ zn n * qrt := mul_nonneg (hzn0 n).le hqrt0.le
      have hzq1 : zn n * qrt < 1 := (mul_le_of_le_one_right (hzn0 n).le hqrt1).trans_lt (hzn1 n)
      have hquad : (1 - zn n * qrt)^2 ≤ 1 - 2 * (zn n * qrt) * ⟪yz.1, yz.2⟫_ℝ + (zn n * qrt)^2 := by
        nlinarith [mul_le_mul_of_nonneg_left hdot hzq0]
      have hsq : 1 - zn n * qrt ≤ Real.sqrt (1 - 2 * (zn n * qrt) * ⟪yz.1, yz.2⟫_ℝ + (zn n * qrt)^2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - zn n * qrt)]
        exact Real.sqrt_le_sqrt hquad
      have hp_b : p.eval (yz.1 2) ≤ |Mp| := (le_abs_self _).trans ((hMp _ hc1).trans (le_abs_self Mp))
      have hq_b : q.eval (yz.2 2) ≤ |Mq| := (le_abs_self _).trans ((hMq _ hc2).trans (le_abs_self Mq))
      exact div_le_div₀ (by positivity) (mul_le_mul hp_b hq_b (hq _ hc2) (abs_nonneg Mp))
        hden_lo (mul_le_mul_of_nonneg_left hsq hmax_pos.le)
    exact (ofReal_integral_eq_lintegral_ofReal hfn_int hfn_nn).symm
  have hlim_real : Filter.Tendsto (fun n => ∑ l ∈ Finset.range (N + 1),
        (zn n)^l * ((min r t)^l / (max r t)^(l + 1)) *
          (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
          (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw))
      Filter.atTop (nhds (∑ l ∈ Finset.range (N + 1),
        ((min r t)^l / (max r t)^(l + 1)) *
          (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
          (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw))) := by
    have hztend : Filter.Tendsto zn Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine hc.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring_nf
      simpa [zn] using tendsto_const_nhds.sub h0
    have hsum := tendsto_finsetSum (Finset.range (N + 1)) (fun l _ =>
      ((((hztend.pow l).mul_const ((min r t)^l / (max r t)^(l + 1))).mul_const
        (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw)).mul_const
        (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw)))
    simpa only [one_pow, one_mul] using hsum
  have hS_nn : 0 ≤ ∑ l ∈ Finset.range (N + 1),
      ((min r t)^l / (max r t)^(l + 1)) *
        (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
        (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw) := by
    apply ge_of_tendsto hlim_real
    refine Filter.Eventually.of_forall fun n => ?_
    rw [← hfn_eval n]
    apply integral_nonneg_of_ae
    have h3 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
    have h4 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_coord_Icc
    filter_upwards [h3, h4] with yz hc1 hc2
    dsimp [fn]
    exact div_nonneg (mul_nonneg (hp _ hc1) (hq _ hc2)) (mul_nonneg hmax_pos.le (Real.sqrt_nonneg _))
  have hlim_rhs : Filter.Tendsto (fun n => ∫⁻ yz, ENNReal.ofReal (fn n yz) ∂(sphereLaw.prod sphereLaw))
      Filter.atTop (nhds (ENNReal.ofReal (∑ l ∈ Finset.range (N + 1),
        ((min r t)^l / (max r t)^(l + 1)) *
          (∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
          (∫ y, q.eval (y 2) * legendre l (y 2) ∂sphereLaw)))) := by
    simp_rw [hfn_lintegral]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hlim_real
  exact ⟨hS_nn, hfatou.trans_eq hlim_rhs.liminf_eq⟩

private lemma measurable_smul_pos (r : ℝ) : Measurable (fun x : Position => r • x) :=
  measurable_id.const_smul r

private noncomputable def shellMeasure (r : ℝ) (p : ℝ[X]) : Measure Position :=
  (sphereLaw.withDensity (fun x => ENNReal.ofReal (p.eval (x 2)))).map (fun x => r • x)

private theorem shellMeasure_charFun_decay {r : ℝ} (hr : 0 < r) (p : ℝ[X])
    (hp : ∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval a) :
    ∃ C ≥ 0, ∀ k : Position, ‖charFun (shellMeasure r p) k‖ ≤ C / (1 + ‖k‖) := by
  obtain ⟨C0, hC0, hdec⟩ := sphereLaw_poly_fourier_decay p
  let C : ℝ := C0 * max 1 (1 / r)
  refine ⟨C, by dsimp [C]; positivity, fun k => ?_⟩
  have hchar : charFun (shellMeasure r p) k =
      ∫ x, ((p.eval (x 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪r • k, x⟫_ℝ : ℂ)) ∂sphereLaw := by
    rw [charFun_apply, shellMeasure]
    have hmeas_smul : Measurable (fun x : Position => r • x) := measurable_smul_pos r
    have hcont_exp : Continuous (fun y : Position => Complex.exp (⟪y, k⟫_ℝ * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    rw [integral_map hmeas_smul.aemeasurable hcont_exp.aestronglyMeasurable]
    have hdens_meas : Measurable (fun x : Position => ENNReal.ofReal (p.eval (x 2))) :=
      ENNReal.measurable_ofReal.comp (p.continuous.comp ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _))).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [sphereLaw_coord_Icc] with x hx
    rw [ENNReal.toReal_ofReal (hp _ hx), Complex.real_smul, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm x k]
    congr 1; congr 1; push_cast; ring
  rw [hchar]
  refine (hdec (r • k)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hmul : 1 + ‖k‖ ≤ max 1 (1 / r) * (1 + r * ‖k‖) := by
    have h1 : 1 ≤ max 1 (1 / r) := le_max_left _ _
    have h2 : 1 / r ≤ max 1 (1 / r) := le_max_right _ _
    have h3 : ‖k‖ ≤ max 1 (1 / r) * (r * ‖k‖) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hr.le (norm_nonneg k))
      rw [← mul_assoc, one_div_mul_cancel hr.ne', one_mul] at this
      exact this
    nlinarith
  dsimp [C]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hmul hC0]

set_option maxHeartbeats 1200000 in
/-- General finite concentric-shell variational upper bound on beta3D s. -/
theorem shellTrial_beta3D_le {s : ℝ} (_hs : 1 ≤ s) {N : ℕ}
    (shells : List (ℝ × ℝ[X]))
    (hvalid : ∀ sh ∈ shells, 0 < sh.1 ∧ (∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ sh.2.eval a) ∧ sh.2.natDegree ≤ N)
    (hWpos : 0 < (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum) :
    let W := (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum
    let moment := (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum
    let energy := (shells.map fun sh1 => (shells.map fun sh2 =>
      ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range (N + 1),
        ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
          (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
          (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum
    beta3D s ≤ ENNReal.ofReal (energy / (W * moment)) := by
  intro W moment energy
  have c2 : Continuous (fun x : Position => x 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  have hmass_eq (sh : ℝ × ℝ[X]) (hsh : sh ∈ shells) :
      shellMeasure sh.1 sh.2 Set.univ = ENNReal.ofReal (∫ x, sh.2.eval (x 2) ∂sphereLaw) := by
    have ⟨_, hp, _⟩ := hvalid sh hsh
    rw [shellMeasure, Measure.map_apply (measurable_smul_pos sh.1) MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal (sphereLaw_integrable_cont _ (sh.2.continuous.comp c2))
      (by filter_upwards [sphereLaw_coord_Icc] with x hx; exact hp _ hx)).symm
  have hmass_nn (sh : ℝ × ℝ[X]) (hsh : sh ∈ shells) :
      0 ≤ ∫ x, sh.2.eval (x 2) ∂sphereLaw := by
    have ⟨_, hp, _⟩ := hvalid sh hsh
    exact integral_nonneg_of_ae (by filter_upwards [sphereLaw_coord_Icc] with x hx; exact hp _ hx)
  let raw : Measure Position := Measure.sum (fun i : Fin shells.length =>
    shellMeasure shells[i.val].1 shells[i.val].2)
  have hraw_univ : raw Set.univ = ENNReal.ofReal W := by
    dsimp [raw, W]
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hsum_eq : ∑ i : Fin shells.length, shellMeasure shells[i.val].1 shells[i.val].2 Set.univ =
        ∑ i : Fin shells.length, ENNReal.ofReal (∫ x, shells[i.val].2.eval (x 2) ∂sphereLaw) :=
      Finset.sum_congr rfl (fun i _ => hmass_eq _ (List.getElem_mem i.isLt))
    rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hmass_nn _ (List.getElem_mem i.isLt))]
    congr 1
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_get (by simp)
    intro n h1 h2; simp
  have hfin_raw_inst : IsFiniteMeasure raw := ⟨by rw [hraw_univ]; exact ENNReal.ofReal_lt_top⟩
  let μ : Measure Position := (ENNReal.ofReal W)⁻¹ • raw
  have hW_ne0 : ENNReal.ofReal W ≠ 0 := (ENNReal.ofReal_pos.mpr hWpos).ne'
  have hW_top : ENNReal.ofReal W ≠ ∞ := ENNReal.ofReal_ne_top
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, hraw_univ, ENNReal.inv_mul_cancel hW_ne0 hW_top]
  -- Radial moment of μ
  have hmom_sh (sh : ℝ × ℝ[X]) (hsh : sh ∈ shells) :
      ∫⁻ x, radialMomentWeight s x ∂(shellMeasure sh.1 sh.2) =
      ENNReal.ofReal (sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw) := by
    have ⟨hr, hp, _⟩ := hvalid sh hsh
    have hrm_meas : Measurable (radialMomentWeight s) :=
      ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
    rw [shellMeasure, lintegral_map hrm_meas (measurable_smul_pos sh.1)]
    have hdens_meas : Measurable (fun x : Position => ENNReal.ofReal (sh.2.eval (x 2))) :=
      ENNReal.measurable_ofReal.comp (sh.2.continuous.comp c2).measurable
    have hrm_comp : Measurable (fun x : Position => radialMomentWeight s (sh.1 • x)) :=
      hrm_meas.comp (measurable_smul_pos sh.1)
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hrm_comp]
    have hae : ∀ᵐ x ∂sphereLaw,
        ENNReal.ofReal (sh.2.eval (x 2)) * radialMomentWeight s (sh.1 • x) =
        ENNReal.ofReal (sh.1^(s - 1)) * ENNReal.ofReal (sh.2.eval (x 2)) := by
      filter_upwards [sphereLaw_unit] with x hx
      simp [radialMomentWeight, norm_smul, Real.norm_of_nonneg hr.le, hx, mul_comm]
    simp only [Pi.mul_apply]
    have hsh_int : Integrable (fun x : Position => sh.2.eval (x 2)) sphereLaw :=
      sphereLaw_integrable_cont (fun x => sh.2.eval (x 2)) (sh.2.continuous.comp c2)
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hsh_int
        (by filter_upwards [sphereLaw_coord_Icc] with x hx; exact hp _ hx),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  have hmom_raw : ∫⁻ x, radialMomentWeight s x ∂raw = ENNReal.ofReal moment := by
    dsimp [raw, moment]
    rw [lintegral_sum_measure, tsum_fintype]
    have hsum_eq : ∑ i : Fin shells.length,
        ∫⁻ x, radialMomentWeight s x ∂(shellMeasure shells[i.val].1 shells[i.val].2) =
        ∑ i : Fin shells.length,
          ENNReal.ofReal (shells[i.val].1^(s - 1) * ∫ x, shells[i.val].2.eval (x 2) ∂sphereLaw) :=
      Finset.sum_congr rfl (fun i _ => hmom_sh _ (List.getElem_mem i.isLt))
    rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hvalid _ (List.getElem_mem i.isLt)).1.le _)
        (hmass_nn _ (List.getElem_mem i.isLt)))]
    congr 1
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_get (by simp)
    intro n h1 h2; simp
  have hmom_pos_real : 0 < moment := by
    -- Every nonzero-mass shell has positive r^(s-1), and total mass W > 0
    have hsum_pos : 0 < ∑ i : Fin shells.length, ∫ x, shells[i.val].2.eval (x 2) ∂sphereLaw := by
      convert hWpos using 1
      rw [← List.sum_ofFn]; congr 1; apply List.ext_get (by simp); intro n h1 h2; simp
    have hex : ∃ i : Fin shells.length, 0 < ∫ x, shells[i.val].2.eval (x 2) ∂sphereLaw := by
      by_contra h
      push Not at h
      have hle : ∑ i : Fin shells.length, ∫ x, shells[i.val].2.eval (x 2) ∂sphereLaw ≤ 0 :=
        Finset.sum_nonpos (fun i _ => h i)
      linarith
    obtain ⟨i0, hi0⟩ := hex
    have hmom_eq : moment = ∑ i : Fin shells.length,
        shells[i.val].1^(s - 1) * ∫ x, shells[i.val].2.eval (x 2) ∂sphereLaw := by
      dsimp [moment]; rw [← List.sum_ofFn]; congr 1; apply List.ext_get (by simp); intro n h1 h2; simp
    rw [hmom_eq]
    have hterm_pos : 0 < shells[i0.val].1^(s - 1) * ∫ x, shells[i0.val].2.eval (x 2) ∂sphereLaw :=
      mul_pos (Real.rpow_pos_of_pos (hvalid _ (List.getElem_mem i0.isLt)).1 _) hi0
    have hterm_nn : ∀ i : Fin shells.length,
        0 ≤ shells[i.val].1^(s - 1) * ∫ x, shells[i.val].2.eval (x 2) ∂sphereLaw :=
      fun i => mul_nonneg (Real.rpow_nonneg (hvalid _ (List.getElem_mem i.isLt)).1.le _)
        (hmass_nn _ (List.getElem_mem i.isLt))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i0))
  have hmom_μ : ∫⁻ x, radialMomentWeight s x ∂μ = (ENNReal.ofReal W)⁻¹ * ENNReal.ofReal moment := by
    simp [μ, lintegral_smul_measure, hmom_raw]
  -- Sobolev condition for μ via O(1/(1+‖k‖)) decay of each shell
  have hsobolev : Integrable (fun k : Position => ‖charFun μ k‖^2 / (1 + ‖k‖^2)) := by
    have hfin_sh (i : Fin shells.length) : IsFiniteMeasure (shellMeasure shells[i.val].1 shells[i.val].2) := by
      constructor; rw [hmass_eq _ (List.getElem_mem i.isLt)]; exact ENNReal.ofReal_lt_top
    have hdec_i (i : Fin shells.length) :
        ∃ C ≥ 0, ∀ k : Position, ‖charFun (shellMeasure shells[i.val].1 shells[i.val].2) k‖ ≤ C / (1 + ‖k‖) :=
      shellMeasure_charFun_decay (hvalid _ (List.getElem_mem i.isLt)).1 _ (hvalid _ (List.getElem_mem i.isLt)).2.1
    choose Ci hCi_nn hCi using hdec_i
    let C : ℝ := W⁻¹ * ∑ i : Fin shells.length, Ci i
    have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.mpr hWpos.le) (Finset.sum_nonneg (fun i _ => hCi_nn i))
    have hchar_bound (k : Position) : ‖charFun μ k‖ ≤ C / (1 + ‖k‖) := by
      have hchar_eq : charFun μ k = ((W : ℂ)⁻¹) * ∑ i : Fin shells.length,
          charFun (shellMeasure shells[i.val].1 shells[i.val].2) k := by
        rw [charFun_apply, show μ = (ENNReal.ofReal W)⁻¹ • raw from rfl, integral_smul_measure]
        have htoReal : (ENNReal.ofReal W)⁻¹.toReal = W⁻¹ := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hWpos.le]
        rw [htoReal, Complex.real_smul, Complex.ofReal_inv]
        congr 1
        have hint_sum : Integrable (fun y : Position => Complex.exp (⟪y, k⟫_ℝ * Complex.I)) raw := by
          have hc : Continuous (fun y : Position => Complex.exp (⟪y, k⟫_ℝ * Complex.I)) :=
            Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
          refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
          rw [Complex.norm_exp_ofReal_mul_I]
        rw [show raw = Measure.sum (fun i : Fin shells.length => shellMeasure shells[i.val].1 shells[i.val].2) from rfl,
          integral_sum_measure hint_sum, tsum_fintype]
        rfl
      rw [hchar_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos]
      calc W⁻¹ * ‖∑ i : Fin shells.length, charFun (shellMeasure shells[i.val].1 shells[i.val].2) k‖
          ≤ W⁻¹ * ∑ i : Fin shells.length, ‖charFun (shellMeasure shells[i.val].1 shells[i.val].2) k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hWpos.le)
        _ ≤ W⁻¹ * ∑ i : Fin shells.length, (Ci i / (1 + ‖k‖)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hCi i k)) (inv_nonneg.mpr hWpos.le)
        _ = C / (1 + ‖k‖) := by dsimp [C]; rw [← Finset.sum_div, mul_div_assoc]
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
  let trial : CoulombTrial s :=
    { measure := μ
      probability := hμ_prob
      sobolev := hsobolev
      moment_pos := by rw [hmom_μ]; exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hW_top) (ENNReal.ofReal_pos.mpr hmom_pos_real).ne'
      moment_finite := by rw [hmom_μ]; exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hW_ne0) ENNReal.ofReal_ne_top }
  -- Bound Coulomb energy of μ.prod μ
  have hcw_meas : Measurable (coulombWeight s) := by
    unfold coulombWeight
    exact (ENNReal.measurable_ofReal.comp
      (((measurable_norm.comp measurable_fst).pow_const _ |>.add
        ((measurable_norm.comp measurable_snd).pow_const _)).div_const 2)).div
      (ENNReal.measurable_ofReal.comp continuous_dist.measurable)
  have hcoul_pair (i j : Fin shells.length) :
      ∫⁻ p, coulombWeight s p ∂((shellMeasure shells[i.val].1 shells[i.val].2).prod
        (shellMeasure shells[j.val].1 shells[j.val].2)) ≤
      ENNReal.ofReal (((shells[i.val].1^s + shells[j.val].1^s) / 2) *
        ∑ l ∈ Finset.range (N + 1),
          ((min shells[i.val].1 shells[j.val].1)^l / (max shells[i.val].1 shells[j.val].1)^(l + 1)) *
            (∫ x, shells[i.val].2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, shells[j.val].2.eval (y 2) * legendre l (y 2) ∂sphereLaw)) := by
    have ⟨hr1, hp1, hN1⟩ := hvalid _ (List.getElem_mem i.isLt)
    have ⟨hr2, hp2, _⟩ := hvalid _ (List.getElem_mem j.isLt)
    let r1 := shells[i.val].1
    let p1 := shells[i.val].2
    let r2 := shells[j.val].1
    let p2 := shells[j.val].2
    have hm1 : Measurable (fun x : Position => r1 • x) := measurable_smul_pos r1
    have hm2 : Measurable (fun y : Position => r2 • y) := measurable_smul_pos r2
    have hd1 : Measurable (fun x : Position => ENNReal.ofReal (p1.eval (x 2))) :=
      ENNReal.measurable_ofReal.comp (p1.continuous.comp c2).measurable
    have hd2 : Measurable (fun y : Position => ENNReal.ofReal (p2.eval (y 2))) :=
      ENNReal.measurable_ofReal.comp (p2.continuous.comp c2).measurable
    have hprod_map : (shellMeasure r1 p1).prod (shellMeasure r2 p2) =
        ((sphereLaw.withDensity (fun x => ENNReal.ofReal (p1.eval (x 2)))).prod
          (sphereLaw.withDensity (fun y => ENNReal.ofReal (p2.eval (y 2))))).map
            (Prod.map (fun x : Position => r1 • x) (fun y : Position => r2 • y)) := by
      have : IsFiniteMeasure (sphereLaw.withDensity (fun x => ENNReal.ofReal (p1.eval (x 2)))) := by
        have hp1_int : Integrable (fun x : Position => p1.eval (x 2)) sphereLaw :=
          sphereLaw_integrable_cont (fun x => p1.eval (x 2)) (p1.continuous.comp c2)
        constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hp1_int
            (by filter_upwards [sphereLaw_coord_Icc] with x hx; exact hp1 _ hx)]
        exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (sphereLaw.withDensity (fun y => ENNReal.ofReal (p2.eval (y 2)))) := by
        have hp2_int : Integrable (fun y : Position => p2.eval (y 2)) sphereLaw :=
          sphereLaw_integrable_cont (fun y => p2.eval (y 2)) (p2.continuous.comp c2)
        constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hp2_int
            (by filter_upwards [sphereLaw_coord_Icc] with y hy; exact hp2 _ hy)]
        exact ENNReal.ofReal_lt_top
      exact Measure.map_prod_map _ _ hm1 hm2
    change ∫⁻ p, coulombWeight s p ∂((shellMeasure r1 p1).prod (shellMeasure r2 p2)) ≤ _
    rw [hprod_map, lintegral_map hcw_meas (hm1.prodMap hm2)]
    rw [lintegral_prod (fun a => coulombWeight s (Prod.map (fun x => r1 • x) (fun y => r2 • y) a))
      (hcw_meas.comp (hm1.prodMap hm2)).aemeasurable]
    simp only [Prod.map_apply]
    have hstep1 : ∫⁻ x, ∫⁻ y, coulombWeight s (r1 • x, r2 • y)
        ∂(sphereLaw.withDensity (fun y => ENNReal.ofReal (p2.eval (y 2))))
        ∂(sphereLaw.withDensity (fun x => ENNReal.ofReal (p1.eval (x 2)))) =
        ∫⁻ yz, ENNReal.ofReal (p1.eval (yz.1 2) * p2.eval (yz.2 2)) *
          coulombWeight s (r1 • yz.1, r2 • yz.2) ∂(sphereLaw.prod sphereLaw) := by
      have hinner_eq (x : Position) :
          ∫⁻ y, coulombWeight s (r1 • x, r2 • y)
            ∂(sphereLaw.withDensity (fun y => ENNReal.ofReal (p2.eval (y 2)))) =
          ∫⁻ y, ENNReal.ofReal (p2.eval (y 2)) * coulombWeight s (r1 • x, r2 • y) ∂sphereLaw :=
        lintegral_withDensity_eq_lintegral_mul _ hd2
          (hcw_meas.comp (measurable_const.prodMk hm2))
      simp_rw [hinner_eq]
      have hmeas_outer : Measurable (fun x : Position =>
          ∫⁻ y, ENNReal.ofReal (p2.eval (y 2)) * coulombWeight s (r1 • x, r2 • y) ∂sphereLaw) :=
        Measurable.lintegral_prod_right' ((hd2.comp measurable_snd).mul (hcw_meas.comp (hm1.prodMap hm2)))
      rw [lintegral_withDensity_eq_lintegral_mul _ hd1 hmeas_outer]
      simp only [Pi.mul_apply]
      have hmeas_prod : Measurable (fun yz : Position × Position =>
          ENNReal.ofReal (p1.eval (yz.1 2) * p2.eval (yz.2 2)) * coulombWeight s (r1 • yz.1, r2 • yz.2)) :=
        (ENNReal.measurable_ofReal.comp
          ((p1.continuous.comp c2).measurable.comp measurable_fst |>.mul
            ((p2.continuous.comp c2).measurable.comp measurable_snd))).mul
          (hcw_meas.comp (hm1.prodMap hm2))
      rw [lintegral_prod _ hmeas_prod.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [sphereLaw_coord_Icc] with x hx
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [sphereLaw_coord_Icc] with y hy
      rw [← mul_assoc, ← ENNReal.ofReal_mul (hp1 _ hx)]
    rw [hstep1]
    have hae_pull : ∀ᵐ yz ∂(sphereLaw.prod sphereLaw),
        ENNReal.ofReal (p1.eval (yz.1 2) * p2.eval (yz.2 2)) * coulombWeight s (r1 • yz.1, r2 • yz.2) =
        ENNReal.ofReal ((r1^s + r2^s) / 2) *
          (ENNReal.ofReal (p1.eval (yz.1 2) * p2.eval (yz.2 2)) / ENNReal.ofReal (dist (r1 • yz.1) (r2 • yz.2))) := by
      have h1 := Measure.quasiMeasurePreserving_fst (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_unit
      have h2 := Measure.quasiMeasurePreserving_snd (μ := sphereLaw) (ν := sphereLaw) |>.ae sphereLaw_unit
      filter_upwards [h1, h2] with yz hu1 hu2
      unfold coulombWeight
      rw [norm_smul, norm_smul, hu1, hu2, mul_one, mul_one,
        Real.norm_of_nonneg hr1.le, Real.norm_of_nonneg hr2.le]
      simp only [ENNReal.div_eq_inv_mul]
      ring
    rw [lintegral_congr_ae hae_pull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpair := (shell_coulomb_pair_le hr1 hr2 hp1 hp2 hN1).2
    refine (mul_le_mul_of_nonneg_left hpair bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hcoul_raw : ∫⁻ p, coulombWeight s p ∂(raw.prod raw) ≤ ENNReal.ofReal energy := by
    have hfin_sh (i : Fin shells.length) : IsFiniteMeasure (shellMeasure shells[i.val].1 shells[i.val].2) :=
      ⟨by rw [hmass_eq _ (List.getElem_mem i.isLt)]; exact ENNReal.ofReal_lt_top⟩
    have hprod_expand : ∫⁻ p, coulombWeight s p ∂(raw.prod raw) =
        ∑ i : Fin shells.length, ∑ j : Fin shells.length,
          ∫⁻ p, coulombWeight s p ∂((shellMeasure shells[i.val].1 shells[i.val].2).prod
            (shellMeasure shells[j.val].1 shells[j.val].2)) := by
      rw [lintegral_prod _ hcw_meas.aemeasurable]
      have hinner (x : Position) : ∫⁻ y, coulombWeight s (x, y) ∂raw =
          ∑ j : Fin shells.length, ∫⁻ y, coulombWeight s (x, y) ∂(shellMeasure shells[j.val].1 shells[j.val].2) := by
        rw [show raw = Measure.sum (fun j : Fin shells.length => shellMeasure shells[j.val].1 shells[j.val].2) from rfl,
          lintegral_sum_measure, tsum_fintype]
      simp_rw [hinner]
      rw [show raw = Measure.sum (fun i : Fin shells.length => shellMeasure shells[i.val].1 shells[i.val].2) from rfl,
        lintegral_sum_measure, tsum_fintype]
      apply Finset.sum_congr rfl; intro i _
      have := hfin_sh i
      rw [lintegral_finsetSum _ (fun j _ => by
        have := hfin_sh j
        exact Measurable.lintegral_prod_right' hcw_meas)]
      apply Finset.sum_congr rfl; intro j _
      have := hfin_sh j
      exact (lintegral_prod _ hcw_meas.aemeasurable).symm
    rw [hprod_expand]
    have hsum_le :
        ∑ i : Fin shells.length, ∑ j : Fin shells.length,
          ∫⁻ p, coulombWeight s p ∂((shellMeasure shells[i.val].1 shells[i.val].2).prod
            (shellMeasure shells[j.val].1 shells[j.val].2)) ≤
        ∑ i : Fin shells.length, ∑ j : Fin shells.length,
          ENNReal.ofReal (((shells[i.val].1^s + shells[j.val].1^s) / 2) *
            ∑ l ∈ Finset.range (N + 1),
              ((min shells[i.val].1 shells[j.val].1)^l / (max shells[i.val].1 shells[j.val].1)^(l + 1)) *
                (∫ x, shells[i.val].2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                (∫ y, shells[j.val].2.eval (y 2) * legendre l (y 2) ∂sphereLaw)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcoul_pair i j))
    refine hsum_le.trans ?_
    have hterm_nn (i j : Fin shells.length) :
        0 ≤ ((shells[i.val].1^s + shells[j.val].1^s) / 2) *
          ∑ l ∈ Finset.range (N + 1),
            ((min shells[i.val].1 shells[j.val].1)^l / (max shells[i.val].1 shells[j.val].1)^(l + 1)) *
              (∫ x, shells[i.val].2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
              (∫ y, shells[j.val].2.eval (y 2) * legendre l (y 2) ∂sphereLaw) := by
      have ⟨hr1, hp1, hN1⟩ := hvalid _ (List.getElem_mem i.isLt)
      have ⟨hr2, hp2, _⟩ := hvalid _ (List.getElem_mem j.isLt)
      exact mul_nonneg (by positivity) (shell_coulomb_pair_le hr1 hr2 hp1 hp2 hN1).1
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hterm_nn _ j)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hterm_nn i j))]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    dsimp [energy]
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_get (by simp)
    intro i hi1 hi2
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_get (by simp)
    intro j hj1 hj2
    simp
  -- Finish beta3D s ≤ trial.quotient ≤ ENNReal.ofReal (energy / (W * moment))
  refine (beta3D_le_trial trial).trans ?_
  unfold CoulombTrial.quotient
  change (∫⁻ p, coulombWeight s p ∂(μ.prod μ)) / (∫⁻ x, radialMomentWeight s x ∂μ) ≤ _
  have hμ_prod : μ.prod μ = ((ENNReal.ofReal W)⁻¹ * (ENNReal.ofReal W)⁻¹) • raw.prod raw := by
    dsimp [μ]; rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [hμ_prod, lintegral_smul_measure, smul_eq_mul, hmom_μ]
  have hnum_le : ((ENNReal.ofReal W)⁻¹ * (ENNReal.ofReal W)⁻¹) *
      ∫⁻ p, coulombWeight s p ∂(raw.prod raw) ≤
      ((ENNReal.ofReal W)⁻¹ * (ENNReal.ofReal W)⁻¹) * ENNReal.ofReal energy := by gcongr
  refine (ENNReal.div_le_div_right hnum_le _).trans ?_
  rw [ENNReal.ofReal_div_of_pos (mul_pos hWpos hmom_pos_real),
    ENNReal.ofReal_mul hWpos.le, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hW_ne0) (Or.inl hW_top),
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hW_top)) (Or.inl (ENNReal.inv_ne_top.mpr hW_ne0)),
    inv_inv]
  have heq : (ENNReal.ofReal W * (ENNReal.ofReal moment)⁻¹) *
      ((ENNReal.ofReal W)⁻¹ * (ENNReal.ofReal W)⁻¹ * ENNReal.ofReal energy) =
      ((ENNReal.ofReal W)⁻¹ * (ENNReal.ofReal moment)⁻¹) * ENNReal.ofReal energy := by
    calc (ENNReal.ofReal W * (ENNReal.ofReal moment)⁻¹) *
          ((ENNReal.ofReal W)⁻¹ * (ENNReal.ofReal W)⁻¹ * ENNReal.ofReal energy)
        = (ENNReal.ofReal W * (ENNReal.ofReal W)⁻¹) *
          (((ENNReal.ofReal W)⁻¹ * (ENNReal.ofReal moment)⁻¹) * ENNReal.ofReal energy) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hW_ne0 hW_top, one_mul]
  exact heq.le

private theorem rat_cast_list_sum (xs : List ℚ) :
    ((xs.sum : ℚ) : ℝ) = (xs.map fun (q : ℚ) => (q : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]

private theorem radial_mass_pos :
    0 < ((shellTrial shellMassCounts (41/40)).map Prod.snd).sum := by
  decide +kernel

/-- Physical 3D variational upper bound at s = 4 via concentric uniform spherical shells. -/
theorem radial_upper_s4 : beta3D 4 ≤ 9426559 / 10000000 := by
  let shQ := shellTrial shellMassCounts (41/40)
  let shells : List (ℝ × ℝ[X]) := shQ.map fun p => ((p.1 : ℝ), C (p.2 : ℝ))
  have hshQ_pos : ∀ p ∈ shQ, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp
    obtain ⟨⟨w, i⟩, _, h⟩ := List.mem_filterMap.mp hp
    dsimp only at h
    split_ifs at h with hw
    obtain rfl := Option.some.inj h
    exact ⟨pow_pos (by norm_num) _, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)⟩
  have hvalid : ∀ sh ∈ shells, 0 < sh.1 ∧ (∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ sh.2.eval a) ∧ sh.2.natDegree ≤ 0 := by
    intro sh hsh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsh
    obtain ⟨hp1, hp2⟩ := hshQ_pos p hp
    refine ⟨Rat.cast_pos.mpr hp1, fun a _ => by simp [Rat.cast_nonneg.mpr hp2.le], by simp⟩
  have hW_eq : (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
      ((shQ.map Prod.snd).sum : ℝ) := by
    rw [rat_cast_list_sum]
    simp only [shells, List.map_map, Function.comp_def, eval_C, integral_const, probReal_univ, one_smul]
  have hWpos : 0 < (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum := by
    rw [hW_eq]; exact Rat.cast_pos.mpr radial_mass_pos
  have hbound := shellTrial_beta3D_le (s := (4 : ℝ)) (by norm_num) (N := 0) shells hvalid hWpos
  dsimp only at hbound
  have hquot_eq :
      ((shells.map fun sh1 => (shells.map fun sh2 =>
        ((sh1.1^(4:ℝ) + sh2.1^(4:ℝ)) / 2) * ∑ l ∈ Finset.range 1,
          ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
            (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum) /
      ((shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum *
        (shells.map fun sh => sh.1^((4:ℝ) - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum) =
      (shellQuotientS4 shQ : ℝ) := by
    unfold shellQuotientS4
    rw [hW_eq, Rat.cast_div, Rat.cast_mul]
    have hmom_eq : (shells.map fun sh => sh.1^((4:ℝ) - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
        (((shQ.map fun (r, w) => (w * r^3 : ℚ)).sum : ℚ) : ℝ) := by
      rw [rat_cast_list_sum]
      simp only [shells, List.map_map, Function.comp_def, eval_C, integral_const, probReal_univ,
        one_smul]
      congr 1
      apply List.map_congr_left
      intro ⟨r, w⟩ _
      have hr4 : ((r : ℝ))^((4:ℝ) - 1) = (r : ℝ)^3 := by
        rw [show (4:ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hr4]; push_cast; ring
    have henergy_eq :
        (shells.map fun sh1 => (shells.map fun sh2 =>
          ((sh1.1^(4:ℝ) + sh2.1^(4:ℝ)) / 2) * ∑ l ∈ Finset.range 1,
            ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
              (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
              (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum =
        (((shQ.map fun (r, w) => ((shQ.map fun (t, v) => (w * v * ((r^4 + t^4) / (2 * max r t)) : ℚ)).sum : ℚ)).sum : ℚ) : ℝ) := by
      rw [rat_cast_list_sum]
      simp only [shells, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro ⟨r, w⟩ _
      rw [rat_cast_list_sum]
      simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro ⟨t, v⟩ _
      simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, legendre_zero, mul_one,
        eval_C, integral_const, probReal_univ, one_smul]
      have hr4 : (r : ℝ)^(4 : ℝ) = (r : ℝ)^4 := by exact_mod_cast Real.rpow_natCast (r : ℝ) 4
      have ht4 : (t : ℝ)^(4 : ℝ) = (t : ℝ)^4 := by exact_mod_cast Real.rpow_natCast (t : ℝ) 4
      rw [hr4, ht4]
      push_cast
      ring
    rw [hmom_eq, henergy_eq]
  rw [hquot_eq] at hbound
  have hrat : (shellQuotientS4 shQ : ℝ) ≤ (9426559 / 10000000 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr radial_trial_upper_s40
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at this
    exact this
  refine hbound.trans ((ENNReal.ofReal_le_ofReal hrat).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private noncomputable def shellPoly (m : ℤ) : ℝ[X] :=
  C ((m.natAbs : ℝ) + 1) * (C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)) ^ m.natAbs

private theorem shellPoly_nonneg (m : ℤ) {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ (shellPoly m).eval t := by
  unfold shellPoly
  simp only [eval_mul, eval_C, eval_pow]
  apply mul_nonneg (by positivity)
  apply pow_nonneg
  split_ifs
  · simp only [eval_sub, eval_one, eval_X]; linarith [ht.2]
  · simp only [eval_add, eval_one, eval_X]; linarith [ht.1]

private theorem shellPoly_natDegree (m : ℤ) : (shellPoly m).natDegree ≤ m.natAbs := by
  unfold shellPoly
  have hd1 : (C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X : ℝ[X])).natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    split_ifs
    · exact (natDegree_sub_le _ _).trans (by simp)
    · exact (natDegree_add_le _ _).trans (by simp)
  calc (C ((m.natAbs : ℝ) + 1) * (C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)) ^ m.natAbs).natDegree
      ≤ (C ((m.natAbs : ℝ) + 1) : ℝ[X]).natDegree +
          ((C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)) ^ m.natAbs).natDegree := natDegree_mul_le
    _ ≤ 0 + m.natAbs * (C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)).natDegree := by
        rw [natDegree_C]
        exact Nat.add_le_add_left (natDegree_pow_le (p := C (1/2 : ℝ) * (if m < 0 then 1 - X else 1 + X)) (n := m.natAbs)) 0
    _ ≤ 0 + m.natAbs * 1 := by gcongr
    _ = m.natAbs := by omega

private theorem shellPoly_moment (m : ℤ) (l : ℕ) :
    ∫ x, (shellPoly m).eval (x 2) * legendre l (x 2) ∂sphereLaw = (shellMoment m l : ℝ) := by
  have hpoly : (fun x : Position => (shellPoly m).eval (x 2) * legendre l (x 2)) =
      fun x => (shellPoly m * legendrePoly l).eval (x 2) := by
    funext x; simp [legendre]
  rw [hpoly, sphereLaw_eval_poly]
  have hsub := intervalIntegral.integral_comp_sub_mul (a := (0:ℝ)) (b := 1)
    (fun t => (shellPoly m * legendrePoly l).eval t) (by norm_num : (2:ℝ) ≠ 0) 1
  simp only [mul_zero, sub_zero, mul_one, show (1:ℝ) - 2 = -1 by norm_num, smul_eq_mul] at hsub
  rw [show (1/2 : ℝ) * ∫ t in (-1:ℝ)..1, (shellPoly m * legendrePoly l).eval t =
      ∫ u in (0:ℝ)..1, (shellPoly m * legendrePoly l).eval (1 - 2 * u) by rw [hsub]; ring]
  rw [← shellMoment_integral m l]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [eval_mul, show (legendrePoly l).eval (1 - 2 * u) = polarLegendre l u from legendre_polar l u]
  congr 1
  unfold shellPoly shellAngularDensity
  split_ifs <;> simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one, eval_X] <;> ring

private def shellDegrees : List ℤ := [0, 2, -2, 8, -8]

private noncomputable def rowPoly (row : List ℕ) : ℝ[X] :=
  (row.zipWith (fun (w : ℕ) (m : ℤ) => C (w : ℝ) * shellPoly m) shellDegrees).sum

private theorem mem_zipWith_exists {α β γ : Type*} {f : α → β → γ} {xs : List α} {ys : List β} {z : γ}
    (hz : z ∈ xs.zipWith f ys) : ∃ a ∈ xs, ∃ b ∈ ys, f a b = z := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons a as ih =>
    cases ys with
    | nil => simp at hz
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, by simp, b, by simp, rfl⟩
      · obtain ⟨a', ha', b', hb', h⟩ := ih hz
        exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', h⟩

private theorem rowPoly_nonneg (row : List ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ (rowPoly row).eval t := by
  unfold rowPoly
  have hsum : ∀ xs : List ℝ[X], (∀ p ∈ xs, 0 ≤ p.eval t) → 0 ≤ xs.sum.eval t := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.sum_cons, eval_add]
      exact add_nonneg (hxs p (by simp)) (ih fun q hq => hxs q (List.mem_cons_of_mem _ hq))
  apply hsum
  intro p hp
  obtain ⟨w, _, m, _, rfl⟩ := mem_zipWith_exists hp
  simp only [eval_mul, eval_C]
  exact mul_nonneg (Nat.cast_nonneg w) (shellPoly_nonneg m ht)

private theorem rowPoly_natDegree (row : List ℕ) : (rowPoly row).natDegree ≤ 8 := by
  unfold rowPoly
  have hsum : ∀ xs : List ℝ[X], (∀ p ∈ xs, p.natDegree ≤ 8) → xs.sum.natDegree ≤ 8 := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.sum_cons]
      exact (natDegree_add_le _ _).trans (max_le (hxs p (by simp)) (ih fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
  apply hsum
  intro p hp
  obtain ⟨w, _, m, hm, rfl⟩ := mem_zipWith_exists hp
  have hm8 : m.natAbs ≤ 8 := by
    simp only [shellDegrees, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  exact (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact (shellPoly_natDegree m).trans hm8)

private theorem rowPoly_moment (row : List ℕ) (l : ℕ) :
    ∫ x, (rowPoly row).eval (x 2) * legendre l (x 2) ∂sphereLaw =
      ((row.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) (shellDegrees.map fun m => shellMoment m l)).sum : ℝ) := by
  have c2 : Continuous (fun x : Position => x 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  suffices H : ∀ (ws : List ℕ) (ms : List ℤ),
      ∫ x, ((ws.zipWith (fun (w : ℕ) (m : ℤ) => C (w : ℝ) * shellPoly m) ms).sum).eval (x 2) *
        legendre l (x 2) ∂sphereLaw =
      ((ws.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) (ms.map fun m => shellMoment m l)).sum : ℝ) by
    exact H row shellDegrees
  intro ws
  induction ws with
  | nil => intro ms; simp
  | cons w ws ih =>
    intro ms
    cases ms with
    | nil => simp
    | cons m ms =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C,
        add_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
      have h1 : Integrable (fun x : Position => (w : ℝ) * (shellPoly m).eval (x 2) * legendre l (x 2)) sphereLaw :=
        sphereLaw_integrable_cont _ ((continuous_const.mul ((shellPoly m).continuous.comp c2)).mul
          ((legendrePoly l).continuous.comp c2))
      have h2 : Integrable (fun x : Position =>
          ((ws.zipWith (fun (w : ℕ) (m : ℤ) => C (w : ℝ) * shellPoly m) ms).sum).eval (x 2) *
            legendre l (x 2)) sphereLaw :=
        sphereLaw_integrable_cont _ ((((ws.zipWith (fun (w : ℕ) (m : ℤ) => C (w : ℝ) * shellPoly m) ms).sum).continuous.comp c2).mul
          ((legendrePoly l).continuous.comp c2))
      rw [integral_add h1 h2, ih ms]
      congr 1
      have hpull : (fun x : Position => (w : ℝ) * (shellPoly m).eval (x 2) * legendre l (x 2)) =
          fun x => (w : ℝ) * ((shellPoly m).eval (x 2) * legendre l (x 2)) := by funext x; ring
      rw [hpull, integral_const_mul, shellPoly_moment m l]

private theorem ceilingTrials_valid :
    ceilingTrials.all (fun rows =>
      decide (0 < rows.length ∧ rows.all (fun r => decide (r.length = 5)) ∧
        0 < (rows.map List.sum).sum)) = true := by
  decide +kernel

private theorem horner_reverse_fin (xs : List ℚ) (z : ℝ) :
    horner z xs.reverse = ∑ i : Fin xs.length, (xs[i.val] : ℝ) * z^(xs.length - 1 - i.val) := by
  induction xs with
  | nil => simp [horner]
  | cons a as ih =>
    have hhorner_append (ps qs : List ℚ) :
        horner z (ps ++ qs) = horner z ps + z^ps.length * horner z qs := by
      induction ps with
      | nil => simp [horner]
      | cons b bs ihb => simp [horner, ihb, pow_succ]; ring
    rw [List.reverse_cons, hhorner_append, ih, List.length_reverse]
    simp only [horner, mul_zero, add_zero, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_sub_cancel, Nat.sub_zero]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      congr 2; omega

private theorem list_sum_zipIdx_fin {α : Type*} (xs : List α) (f : α → ℕ → ℝ) :
    (xs.zipIdx.map fun p => f p.1 p.2).sum =
      ∑ i : Fin xs.length, f (xs[i.val]'i.isLt) i.val := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get (by simp)
  intro n h1 h2
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn]

private theorem list_sum_zipIdx_fin_rat {α : Type*} (xs : List α) (f : α → ℕ → ℚ) :
    ((xs.zipIdx.map fun p => f p.1 p.2).sum : ℝ) =
      ∑ i : Fin xs.length, (f (xs[i.val]'i.isLt) i.val : ℝ) := by
  rw [rat_cast_list_sum, List.map_map]
  exact list_sum_zipIdx_fin xs (fun a k => (f a k : ℝ))

private theorem list_sum_range_fin (n : ℕ) (f : ℕ → ℚ) :
    (((List.range n).map f).sum : ℝ) = ∑ l ∈ Finset.range n, (f l : ℝ) := by
  rw [rat_cast_list_sum, List.map_map]
  simp only [Function.comp_def]
  have h1 : (List.range n).map (fun x => (f x : ℝ)) = List.ofFn (fun i : Fin n => (f i.val : ℝ)) := by
    apply List.ext_get (by simp)
    intro k h1 h2; simp
  rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun l => (f l : ℝ)) n]

/-- Universal variational ceiling: β_s^{3D} ≤ 4769/5000 for ALL s ≥ 1 (so 1/β_s^{3D} ≥ 5000/4769). -/
theorem variational_ceiling_bound (s : ℝ) (hs : 1 ≤ s) :
    beta3D s ≤ 4769 / 5000 := by
  obtain ⟨rows, hrows, hceil⟩ := angular_shell_ceiling s hs
  have hval := List.all_eq_true.mp ceilingTrials_valid rows hrows
  simp only [decide_eq_true_eq, List.all_eq_true] at hval
  obtain ⟨hlen_pos, hrow_len, hweight_pos⟩ := hval
  let shells : List (ℝ × ℝ[X]) := rows.zipIdx.map fun (row, i) => ((27/25 : ℝ)^i, rowPoly row)
  have hvalid : ∀ sh ∈ shells, 0 < sh.1 ∧ (∀ a ∈ Set.Icc (-1:ℝ) 1, 0 ≤ sh.2.eval a) ∧ sh.2.natDegree ≤ 8 := by
    intro sh hsh
    obtain ⟨⟨row, i⟩, _, rfl⟩ := List.mem_map.mp hsh
    exact ⟨pow_pos (by norm_num) i, fun a ha => rowPoly_nonneg row ha, rowPoly_natDegree row⟩
  have hrow_mass (row : List ℕ) (h5 : row.length = 5) :
      ∫ x, (rowPoly row).eval (x 2) ∂sphereLaw = (row.sum : ℝ) := by
    have h0 := rowPoly_moment row 0
    simp only [legendre_zero, mul_one] at h0
    rw [h0]
    have hm0 : shellDegrees.map (fun m => shellMoment m 0) = [1, 1, 1, 1, 1] := by decide +kernel
    rw [hm0]
    rcases row with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at h5 ⊢
  have hW_eq : (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
      ((rows.map List.sum).sum : ℝ) := by
    have hzip : ∀ (rs : List (List ℕ)) (k : ℕ),
        (∀ r ∈ rs, r.length = 5) →
        ((rs.zipIdx k).map fun (row, _) => ∫ x, (rowPoly row).eval (x 2) ∂sphereLaw).sum =
        ((rs.map List.sum).sum : ℝ) := by
      intro rs
      induction rs with
      | nil => intro k _; simp
      | cons r rs ih =>
        intro k hlen
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        rw [hrow_mass r (hlen r (by simp)), ih (k + 1) (fun x hx => hlen x (List.mem_cons_of_mem _ hx))]
    simpa [shells, List.map_map, Function.comp_def] using hzip rows 0 hrow_len
  have hWpos : 0 < (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum := by
    rw [hW_eq]; exact Nat.cast_pos.mpr hweight_pos
  have hbound := shellTrial_beta3D_le hs (N := 8) shells hvalid hWpos
  dsimp only at hbound
  -- Match the shell energy quotient with angularShellQuotient rows ((27/25)^(1-s))
  let L := rows.length
  let z : ℝ := (27/25 : ℝ)^(1 - s)
  let scale : ℝ := (27/25 : ℝ)^(((L - 1 : ℕ) : ℝ) * (s - 1))
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_shift (i : ℕ) (hi : i < L) :
      z^(L - 1 - i) * scale = ((27/25 : ℝ)^i)^(s - 1) := by
    dsimp [z, scale]
    rw [← Real.rpow_natCast ((27/25 : ℝ)^(1 - s)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (27/25 : ℝ),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    have hcast : ((L - 1 - i : ℕ) : ℝ) + (i : ℝ) = ((L - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show i ≤ L - 1 by omega)
    nlinarith
  have hrad_factor (i j l : ℕ) :
      ((27/25 : ℝ)^i)^(s - 1) * ((25/27 : ℝ)^((j - i) + ((i - j) + (j - i)) * l)) =
      ((27/25 : ℝ)^i)^s * ((min ((27/25 : ℝ)^i) ((27/25 : ℝ)^j))^l /
        (max ((27/25 : ℝ)^i) ((27/25 : ℝ)^j))^(l + 1)) := by
    have hbase : (25/27 : ℝ) = ((27/25 : ℝ))⁻¹ := by norm_num
    have hbpos : (0 : ℝ) < 27/25 := by norm_num
    have hb1 : (1 : ℝ) ≤ 27/25 := by norm_num
    have hri : ((27/25 : ℝ)^i)^s = ((27/25 : ℝ)^i)^(s - 1) * (27/25 : ℝ)^i := by
      nth_rw 1 [show s = (s - 1) + 1 by ring]
      rw [Real.rpow_add (pow_pos hbpos i), Real.rpow_one]
    rw [hri, hbase, inv_pow, mul_assoc]
    congr 1
    rcases le_total i j with hij | hji
    · have hpow_le : (27/25 : ℝ)^i ≤ (27/25 : ℝ)^j := pow_le_pow_right₀ hb1 hij
      rw [min_eq_left hpow_le, max_eq_right hpow_le, Nat.sub_eq_zero_of_le hij, zero_add]
      have hj_eq : j = i + (j - i) := (Nat.add_sub_cancel' hij).symm
      rw [pow_add, pow_mul, mul_inv, pow_succ]
      have h1 : (27/25 : ℝ)^i * ((27/25 : ℝ)^i)^l = ((27/25 : ℝ)^i)^(l + 1) := by rw [pow_succ]; ring
      have h2 : (27/25 : ℝ)^j = (27/25 : ℝ)^i * (27/25 : ℝ)^(j - i) := by conv_lhs => rw [hj_eq, pow_add]
      rw [h2, mul_pow]
      field_simp
    · have hpow_le : (27/25 : ℝ)^j ≤ (27/25 : ℝ)^i := pow_le_pow_right₀ hb1 hji
      rw [min_eq_right hpow_le, max_eq_left hpow_le, Nat.sub_eq_zero_of_le hji, add_zero, zero_add]
      have hi_eq : i = j + (i - j) := (Nat.add_sub_cancel' hji).symm
      rw [pow_mul, pow_succ]
      have h2 : (27/25 : ℝ)^i = (27/25 : ℝ)^j * (27/25 : ℝ)^(i - j) := by conv_lhs => rw [hi_eq, pow_add]
      rw [h2, mul_pow]
      field_simp
  -- Show quotient equals angularShellQuotient rows z
  have hquot_eq :
      ((shells.map fun sh1 => (shells.map fun sh2 =>
        ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
          ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
            (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum) /
      ((shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum *
        (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum) =
      angularShellQuotient rows z := by
    unfold angularShellQuotient
    -- Match denominator and numerator via shellProfile
    let basis := (List.range 9).map fun l => shellDegrees.map fun m => shellMoment m l
    let moments := rows.map fun row => basis.map fun v =>
      (row.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) v).sum
    have hmom_len : moments.length = L := by simp [moments, L]
    have hmom_get (i : Fin L) (l : ℕ) (hl : l < 9) :
        (((moments[i.val]'(by rw [hmom_len]; exact i.isLt))[l]!) : ℝ) =
        ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw := by
      rw [rowPoly_moment]
      have hlt_m : l < (moments[i.val]'(by rw [hmom_len]; exact i.isLt)).length := by
        simp [moments, basis, hl]
      rw [getElem!_pos _ l hlt_m]
      simp only [moments, basis, List.getElem_map, List.getElem_range]
    -- Compare denominator
    let profRaw : List (ℚ × ℚ) := moments.zipIdx.map fun (row, i) =>
      let num := (moments.zipIdx.map fun (other, j) =>
        (List.range 9 |>.map fun l =>
          row[l]! * other[l]! * (25/27 : ℚ)^((j - i) + ((i - j) + (j - i)) * l)).sum).sum
      (num, ((rows.map List.sum).sum : ℚ) * row[0]!)
    have hprof_eq : shellProfile rows = profRaw.reverse := by
      have hzip_cast (row : List ℕ) (v : List ℚ) :
          ((row.flatMap fun (a : ℕ) => [(a : ℚ)]).zipWith (fun (w f : ℚ) => w * f) v) =
          row.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) v := by
        induction row generalizing v with
        | nil => rfl
        | cons w ws ih =>
          cases v with
          | nil => rfl
          | cons f fs => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.zipWith_cons_cons, ih]
      unfold shellProfile
      dsimp only
      have hmom_eq : (rows.map fun row =>
          ((List.range 9).map fun l => ([0, 2, -2, 8, -8] : List ℤ).map fun m => shellMoment m l).map
            fun v => (row.zipWith (fun w f => (w : ℚ) * f) v).sum) = moments := by
        have hzip_bind (row : List ℕ) (v : List ℚ) :
            (row.zipWith (fun w f => (w : ℚ) * f) v) =
            row.zipWith (fun (w : ℕ) (f : ℚ) => (w : ℚ) * f) v := by
          simpa [Bind.bind, Pure.pure, List.bind_eq_flatMap] using hzip_cast row v
        simp only [moments, basis, shellDegrees, hzip_bind]
      rw [hmom_eq]
    have hprof_len : profRaw.length = L := by simp [profRaw, moments, L]
    have hden_eq :
        horner z ((shellProfile rows).map Prod.snd) * scale =
        (shells.map fun sh => ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum *
          (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum := by
      rw [hW_eq, hprof_eq, List.map_reverse, horner_reverse_fin, Finset.sum_mul]
      have hlen_snd : (profRaw.map Prod.snd).length = L := by simp [hprof_len]
      have hlhs : ∑ i : Fin (profRaw.map Prod.snd).length,
          ((profRaw.map Prod.snd)[i.val] : ℝ) * z^((profRaw.map Prod.snd).length - 1 - i.val) * scale =
          ∑ i : Fin L, ((rows.map List.sum).sum : ℝ) *
            (((27/25 : ℝ)^i.val)^(s - 1) * ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) ∂sphereLaw) := by
        refine Finset.sum_equiv (finCongr hlen_snd) (fun _ => by simp) (fun i _ => ?_)
        have hi : i.val < L := by rw [← hlen_snd]; exact i.isLt
        have hget : ((profRaw.map Prod.snd)[i.val] : ℝ) =
            ((rows.map List.sum).sum : ℝ) *
              (((moments[i.val]'(by rw [hmom_len]; exact hi))[0]!) : ℝ) := by
          simp only [profRaw, List.getElem_map, List.getElem_zipIdx, zero_add, Rat.cast_mul, Rat.cast_natCast]
        have hsub_len : (profRaw.map Prod.snd).length - 1 - i.val = L - 1 - i.val :=
          congrArg (fun n => n - 1 - i.val) hlen_snd
        rw [hget, hsub_len, mul_assoc, hpow_shift i.val hi]
        have hm0 := hmom_get ⟨i.val, hi⟩ 0 (by omega)
        simp only [legendre_zero, mul_one] at hm0
        rw [hm0]
        simp only [finCongr_apply, Fin.val_cast]
        ring
      rw [hlhs, ← Finset.mul_sum]
      congr 1
      have hmom_sum : (shells.map fun sh => sh.1^(s - 1) * ∫ x, sh.2.eval (x 2) ∂sphereLaw).sum =
          ∑ i : Fin L, ((27/25 : ℝ)^i.val)^(s - 1) *
            ∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) ∂sphereLaw := by
        dsimp [shells]
        rw [List.map_map]
        exact list_sum_zipIdx_fin rows (fun row k => ((27/25 : ℝ)^k)^(s - 1) *
          ∫ x, (rowPoly row).eval (x 2) ∂sphereLaw)
      rw [hmom_sum]
    have hnum_eq :
        horner z ((shellProfile rows).map Prod.fst) * scale =
        (shells.map fun sh1 => (shells.map fun sh2 =>
          ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
            ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
              (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
              (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum := by
      let A (i j : Fin L) : ℝ :=
        ∑ l ∈ Finset.range 9,
          ((min ((27/25 : ℝ)^i.val) ((27/25 : ℝ)^j.val))^l /
            (max ((27/25 : ℝ)^i.val) ((27/25 : ℝ)^j.val))^(l + 1)) *
            (∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw)
      have hA_symm (i j : Fin L) : A i j = A j i := by
        dsimp [A]
        apply Finset.sum_congr rfl; intro l _
        rw [min_comm, max_comm]; ring
      have hrhs :
          (shells.map fun sh1 => (shells.map fun sh2 =>
            ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
              ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
                (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum =
          ∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^i.val)^s * A i j := by
        have hstep1 :
            (shells.map fun sh1 => (shells.map fun sh2 =>
              ((sh1.1^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
                ((min sh1.1 sh2.1)^l / (max sh1.1 sh2.1)^(l + 1)) *
                  (∫ x, sh1.2.eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                  (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum).sum =
            ∑ i : Fin L, ∑ j : Fin L, ((((27/25 : ℝ)^i.val)^s + ((27/25 : ℝ)^j.val)^s) / 2) * A i j := by
          dsimp [shells]
          rw [List.map_map]
          simp only [Function.comp_def]
          rw [list_sum_zipIdx_fin rows (fun r1 i =>
            ((rows.zipIdx.map fun x => ((27/25 : ℝ)^x.2, rowPoly x.1)).map fun sh2 =>
              ((((27/25 : ℝ)^i)^s + sh2.1^s) / 2) * ∑ l ∈ Finset.range 9,
                ((min ((27/25 : ℝ)^i) sh2.1)^l / (max ((27/25 : ℝ)^i) sh2.1)^(l + 1)) *
                  (∫ x, (rowPoly r1).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                  (∫ y, sh2.2.eval (y 2) * legendre l (y 2) ∂sphereLaw)).sum)]
          apply Finset.sum_congr rfl; intro i _
          rw [List.map_map]
          simp only [Function.comp_def]
          exact list_sum_zipIdx_fin rows (fun r2 j =>
            ((((27/25 : ℝ)^i.val)^s + ((27/25 : ℝ)^j)^s) / 2) * ∑ l ∈ Finset.range 9,
              ((min ((27/25 : ℝ)^i.val) ((27/25 : ℝ)^j))^l / (max ((27/25 : ℝ)^i.val) ((27/25 : ℝ)^j))^(l + 1)) *
                (∫ x, (rowPoly (rows[i.val]'i.isLt)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
                (∫ y, (rowPoly r2).eval (y 2) * legendre l (y 2) ∂sphereLaw))
        rw [hstep1]
        have hsplit : ∑ i : Fin L, ∑ j : Fin L, ((((27/25 : ℝ)^i.val)^s + ((27/25 : ℝ)^j.val)^s) / 2) * A i j =
            (1/2 : ℝ) * (∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^i.val)^s * A i j) +
            (1/2 : ℝ) * (∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^j.val)^s * A i j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        have hswap : ∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^j.val)^s * A i j =
            ∑ i : Fin L, ∑ j : Fin L, ((27/25 : ℝ)^i.val)^s * A i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro i _
          rw [hA_symm i j]
        rw [hsplit, hswap]; ring
      rw [hrhs, hprof_eq, List.map_reverse, horner_reverse_fin, Finset.sum_mul]
      have hlen_fst : (profRaw.map Prod.fst).length = L := by simp [hprof_len]
      refine Finset.sum_equiv (finCongr hlen_fst) (fun _ => by simp) (fun i _ => ?_)
      have hi : i.val < L := by rw [← hlen_fst]; exact i.isLt
      have hget : ((profRaw.map Prod.fst)[i.val] : ℝ) =
          ∑ j : Fin L, ∑ l ∈ Finset.range 9,
            (((moments[i.val]'(by rw [hmom_len]; exact hi))[l]!) : ℝ) *
            (((moments[j.val]'(by rw [hmom_len]; exact j.isLt))[l]!) : ℝ) *
            ((25/27 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l)) := by
        simp only [profRaw, List.getElem_map, List.getElem_zipIdx, zero_add]
        rw [list_sum_zipIdx_fin_rat moments (fun other j =>
          ((List.range 9).map fun l =>
            (moments[i.val]'(by rw [hmom_len]; exact hi))[l]! * other[l]! *
              (25/27 : ℚ)^((j - i.val) + ((i.val - j) + (j - i.val)) * l)).sum)]
        refine Finset.sum_equiv (finCongr hmom_len) (fun _ => by simp) (fun j _ => ?_)
        rw [list_sum_range_fin]
        apply Finset.sum_congr rfl; intro l _
        simp only [finCongr_apply, Fin.val_cast, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
      have hsub_len : (profRaw.map Prod.fst).length - 1 - i.val = L - 1 - i.val :=
        congrArg (fun n => n - 1 - i.val) hlen_fst
      rw [hget, hsub_len, mul_assoc, hpow_shift i.val hi, Finset.sum_mul]
      simp only [finCongr_apply, Fin.val_cast]
      apply Finset.sum_congr rfl; intro j _
      dsimp [A]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      have hl9 : l < 9 := Finset.mem_range.mp hl
      rw [hmom_get ⟨i.val, hi⟩ l hl9, hmom_get j l hl9]
      have hrf := hrad_factor i.val j.val l
      calc (∫ x, (rowPoly (rows[i.val]'hi)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
            (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw) *
            (25/27 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l) *
            ((27/25 : ℝ)^i.val)^(s - 1)
          = (((27/25 : ℝ)^i.val)^(s - 1) *
              (25/27 : ℝ)^((j.val - i.val) + ((i.val - j.val) + (j.val - i.val)) * l)) *
            ((∫ x, (rowPoly (rows[i.val]'hi)).eval (x 2) * legendre l (x 2) ∂sphereLaw) *
             (∫ y, (rowPoly (rows[j.val]'j.isLt)).eval (y 2) * legendre l (y 2) ∂sphereLaw)) := by ring
        _ = _ := by rw [hrf]; ring
    rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hscale_pos.ne']
  rw [hquot_eq] at hbound
  refine hbound.trans ((ENNReal.ofReal_le_ofReal hceil).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end W4Ionization.Universal
