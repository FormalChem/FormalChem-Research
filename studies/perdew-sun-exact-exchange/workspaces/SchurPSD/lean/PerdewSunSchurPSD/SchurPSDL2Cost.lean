import PerdewSunSchurPSD.M3NonSphericalN2

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
noncomputable section

namespace PerdewSunSchurPSD

/-- Near the diagonal use the locally integrable inverse square. Away from it the
density product suffices. This is the moment argument from StructuralObstructions. -/
theorem schur_hartree_of_moment (ρ : Space → ℝ) (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hm : Integrable fun x => ρ x^(4/3:ℝ)) : HasCoulombEnergy ρ := by
  let m (x : Space) := ρ x^(4/3:ℝ)
  let k := (Metric.ball (0:Space) 1).indicator (fun z => (‖z‖^2)⁻¹)
  have hk : Integrable k := by
    apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp [Space]) (by norm_num [Space])
    · exact .of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _)]
        norm_num
    · fun_prop
  have hkn (z : Space) : 0 ≤ k z := Set.indicator_nonneg (fun _ _ => by positivity) _
  have mn x : 0 ≤ m x := Real.rpow_nonneg (hn x) _
  have ha : Integrable (fun z : PairSpace => m z.1 * k (z.2-z.1)) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hm.mul_prod hk)
  have hb : Integrable (fun z : PairSpace => m z.2 * k (z.1-z.2)) :=
    (measurePreserving_prod_sub_swap volume volume).integrable_comp_of_integrable (hm.mul_prod hk)
  refine (((hi.mul_prod hi).add (hm.mul_prod hm)).add (ha.add hb)).mono' ?_ (.of_forall fun z => ?_)
  · exact (((measurable_const.div (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume)).mul (hi.mul_prod hi).aestronglyMeasurable
  have hK : 0 ≤ coulombHalf z.1 z.2 := by unfold coulombHalf; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hK (mul_nonneg (hn _) (hn _)))]
  change coulombHalf z.1 z.2 * (ρ z.1 * ρ z.2) ≤ ρ z.1 * ρ z.2 + m z.1 * m z.2 +
    (m z.1 * k (z.2-z.1) + m z.2 * k (z.1-z.2))
  by_cases hr : ‖z.1-z.2‖ < 1
  · have ka : k (z.1-z.2) = ‖z.1-z.2‖⁻¹^2 := by simp [k, Metric.mem_ball, hr]
    have kb : k (z.2-z.1) = ‖z.1-z.2‖⁻¹^2 := by simp [k, Metric.mem_ball, norm_sub_rev z.2 z.1, hr]
    let a := ρ z.1^(1/3:ℝ)
    let b := ρ z.2^(1/3:ℝ)
    let t := ‖z.1-z.2‖⁻¹
    have cube (x : Space) : (ρ x^(1/3:ℝ))^3 = ρ x := by
      simpa [one_div] using Real.rpow_inv_natCast_pow (hn x) (by decide : 3 ≠ 0)
    have fourth (x : Space) : m x = (ρ x^(1/3:ℝ))^4 := by
      dsimp only [m]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (hn x)]
      norm_num
    rw [ka, kb, ← cube z.1, ← cube z.2, fourth, fourth]
    change 1/(2*‖z.1-z.2‖) * (a^3*b^3) ≤ a^3*b^3 + a^4*b^4 + (a^4*t^2 + b^4*t^2)
    rw [show 1/(2*‖z.1-z.2‖) = t/2 by dsimp [t]; ring]
    have prod : 0 ≤ a^3*b^3 := mul_nonneg (pow_nonneg (Real.rpow_nonneg (hn _) _) _) (pow_nonneg (Real.rpow_nonneg (hn _) _) _)
    nlinarith only [sq_nonneg (a^2*b^2-a*b*t), sq_nonneg ((a^2-b^2)*t), prod,
      sq_nonneg (a^2*b^2), sq_nonneg (a^2*t), sq_nonneg (b^2*t)]
  · have small : coulombHalf z.1 z.2 ≤ 1 := by
      unfold coulombHalf
      apply (div_le_iff₀ (by linarith)).2
      linarith
    have h := mul_le_mul_of_nonneg_right small (mul_nonneg (hn z.1) (hn z.2))
    linarith only [h, mul_nonneg (mn z.1) (mn z.2), mul_nonneg (mn z.1) (hkn (z.2-z.1)),
      mul_nonneg (mn z.2) (hkn (z.1-z.2))]

variable {N : ℕ} (γ : FiniteRankRDM N)

/-- Symmetrize the two translated copies of the square density before integrating. -/
private theorem pair_cost (hq : Integrable fun x => density γ x ^ 2)
    (K : Space → ℝ) (hk : Integrable K) (hm : Measurable K) (hn : ∀ x, 0 ≤ K x)
    (he : ∀ x y, K (x-y) = K (y-x)) :
    Integrable (fun z : PairSpace => density γ z.1 * density γ z.2 * K (z.1-z.2)) ∧
    (∫ x, ∫ y, density γ x * density γ y * K (x-y)) ≤
      (∫ x, density γ x ^ 2) * ∫ x, K x := by
  let U (z : PairSpace) := density γ z.1 ^ 2 * K (z.2-z.1)
  let D (z : PairSpace) := density γ z.1 * density γ z.2 * K (z.1-z.2)
  have hu : Integrable U :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hq.mul_prod hk)
  have hv : Integrable (fun z : PairSpace => U z.swap) := hu.swap
  have hu' : (∫ z, U z) = (∫ x, density γ x ^ 2) * ∫ x, K x := by
    rw [show (∫ z, U z) = ∫ x, ∫ y, U (x,y) from integral_prod U hu]
    simp only [U, integral_const_mul, integral_sub_right_eq_self, integral_mul_const]
  have hdom (z : PairSpace) : D z ≤ 1/2 * (U z + U z.swap) := by
    dsimp [U, D]
    rw [he z.2 z.1]
    linarith only [mul_nonneg (sq_nonneg (density γ z.1 - density γ z.2)) (hn (z.1-z.2))]
  have hi : Integrable (fun z : PairSpace => 1/2 * (U z + U z.swap)) :=
    (hu.add hv).const_mul _
  have hd : Integrable D := by
    apply hi.mono'
    · exact ((density_integrable γ).mul_prod (density_integrable γ)).aestronglyMeasurable.mul
        (hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    · refine .of_forall fun z => ?_
      have h : 0 ≤ D z := mul_nonneg (mul_nonneg (density_nonneg γ _) (density_nonneg γ _)) (hn _)
      rw [Real.norm_of_nonneg h]
      exact hdom z
  refine ⟨hd, ?_⟩
  change (∫ x, ∫ y, D (x,y)) ≤ _
  rw [← integral_prod D hd, ← hu']
  apply (integral_mono hd hi hdom).trans
  rw [integral_const_mul, integral_add hu hv,
    show (∫ z : PairSpace, U z.swap) = ∫ z, U z from integral_prod_swap U]
  exact le_of_eq (by ring)

private theorem l2_scaled_slack (s α : ℝ) (hs : 0 < s) (f : ℝ → ℝ) (x y : Space) :
    dualSlack (fun _ => α*s) (scaledKernel s f) x y =
      s * radialPenalty α f ‖s • (x-y)‖ := by
  rw [dualSlack, radialPenalty, mul_max_of_nonneg _ _ hs.le, mul_zero]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, scaledKernel, coulombHalf]
  congr 1
  by_cases h : ‖x-y‖ = 0
  · simp [h]; ring
  · field_simp
    ring

/-- A radial dual at arbitrary positive scale. The contact cost scales as s,
and the excess as the inverse square of s. -/
theorem schur_psd_l2_cost
    (hi : Integrable fun x => density γ x ^ (4/3:ℝ))
    (hq : Integrable fun x => density γ x ^ 2)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) (hM : ∀ r, |f r| ≤ M)
    (hrf : IntegrableOn (fun r : ℝ => r^2 * radialPenalty α f r) (Set.Ioi 0))
    (hpsd : 0 ≤ ∫ x, ∫ y, scaledKernel s f x y * exchangeHole γ x y) :
    exchangeMagnitude γ ≤ α*s * (∫ x, density γ x) +
      (4*Real.pi * ∫ r in Set.Ioi (0:ℝ), r^2 * radialPenalty α f r) *
        (∫ x, density γ x ^ 2) / s^2 := by
  let G (z : Space) := radialPenalty α f ‖z‖
  let K (z : Space) := s * G (s • z)
  have hg : Integrable G := (integrable_fun_norm_addHaar volume).2 (by simpa [Space] using hrf)
  have hk : Integrable K := (hg.comp_smul hs.ne').const_mul _
  have hm : Measurable K := by dsimp [K, G, radialPenalty]; fun_prop
  have he (x y : Space) : K (x-y) = K (y-x) := by
    dsimp [K, G]
    rw [norm_smul, norm_smul, norm_sub_rev]
  have hsl (x y : Space) : dualSlack (fun _ => α*s) (scaledKernel s f) x y = K (x-y) :=
    l2_scaled_slack s α hs f x y
  obtain ⟨hd, hcost⟩ := pair_cost γ hq K hk hm (fun _ => mul_nonneg hs.le (le_max_left _ _)) he
  have hρ := density_integrable γ
  have hh := exchangeHole_integrable γ
  have hc := schur_hartree_of_moment _ (density_nonneg γ) hρ hi
  have hdual : DualIntegrable γ (fun _ => α*s) (scaledKernel s f) := by
    refine ⟨?_, ?_, hh.const_mul _, hρ.const_mul _, ?_⟩
    · refine hc.mono' ?_ (.of_forall fun z => ?_)
      · exact ((measurable_const.div
          (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
          AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume).mul
            hh.aestronglyMeasurable
      · have hn : 0 ≤ coulombHalf z.1 z.2 := by unfold coulombHalf; positivity
        rw [Real.norm_of_nonneg (mul_nonneg hn (exchangeHole_nonneg γ _ _))]
        exact mul_le_mul_of_nonneg_left (exchangeHole_le_density_mul γ _ _) hn
    · have hF : Continuous (fun z : PairSpace => scaledKernel s f z.1 z.2) := by
        unfold scaledKernel
        fun_prop
      exact hh.bdd_mul hF.aestronglyMeasurable (.of_forall fun z => by
        change |s*f _| ≤ s*M
        rw [abs_mul, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_left (hM _) hs.le)
    · simp_rw [hsl]
      exact hd
  have h := schur_psd_exchange_dual γ _ (fun _ => mul_nonneg hα hs.le) _ hdual hpsd
  simp_rw [hsl, integral_const_mul] at h
  apply h.trans
  apply add_le_add le_rfl
  apply hcost.trans_eq
  have hscale : (∫ z, K z) = s * ((s^3)⁻¹ * ∫ z, G z) := by
    dsimp only [K]
    rw [integral_const_mul]
    congr 1
    simpa [Space] using Measure.integral_comp_smul_of_nonneg volume G s (hR := hs.le)
  rw [hscale, show (∫ z, G z) = _ from radial_integral_three (radialPenalty α f)]
  field_simp

/-- Scaling multiplies both the frequencies and the masses by s. -/
theorem schur_scaled_sinc_psd (atoms : List (ℚ × ℚ))
    (hp : ∀ p ∈ atoms, 0 < p.1 ∧ 0 < p.2) {s : ℝ} (hs : 0 < s) :
    0 ≤ ∫ x, ∫ y, scaledKernel s
      (fun r => (atoms.map fun p => (p.2:ℝ)*Real.sinc ((p.1:ℝ)*r)).sum) x y *
        exchangeHole γ x y := by
  let l := atoms.map fun p => (s*(p.1:ℝ), s*(p.2:ℝ))
  have hw : ∀ p ∈ l, 0 ≤ p.2 := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact mul_nonneg hs.le (by exact_mod_cast (hp q hq).2.le)
  have he (x y : Space) : scaledKernel s
      (fun r => (atoms.map fun p => (p.2:ℝ)*Real.sinc ((p.1:ℝ)*r)).sum) x y =
      (l.map fun p => p.2*Real.sinc (p.1*‖x-y‖)).sum := by
    dsimp only [scaledKernel, l, List.map_map, Function.comp_def]
    clear hw hp l
    induction atoms with
    | nil => simp
    | cons p atoms ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
      rw [show s * (p.1:ℝ) * ‖x-y‖ = (p.1:ℝ)*(s*‖x-y‖) by ring]
      ring
  simp_rw [he]
  exact sinc_sum_psd γ l hw

end PerdewSunSchurPSD
