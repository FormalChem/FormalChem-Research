module

public import FormalChemResearch.UniversalIonization.Screening.VariationalBridge.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal
open MeasureTheory Polynomial
open scoped InnerProductSpace ENNReal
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

noncomputable def shellMeasure (r : ℝ) (p : ℝ[X]) : Measure Position :=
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

theorem rat_cast_list_sum (xs : List ℚ) :
    ((xs.sum : ℚ) : ℝ) = (xs.map fun (q : ℚ) => (q : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]

theorem radial_mass_pos :
    0 < ((shellTrial shellMassCounts (41/40)).map Prod.snd).sum := by
  decide +kernel

end AtomicIonization.Universal
