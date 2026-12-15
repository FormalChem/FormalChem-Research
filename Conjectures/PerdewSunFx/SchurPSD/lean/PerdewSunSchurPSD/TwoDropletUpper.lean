import PerdewSunSchurPSD.CoreTangent
import PerdewSunSchurPSD.TwoDropletObstruction
import PerdewSunSchurPSD.M1ContactBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace PerdewSunSchurPSD.TwoDroplet

private def pair (f g : Space → ℝ) (z : PairSpace) :=
  coulombHalf z.1 z.2 * f z.1 * g z.2

private theorem pair_int {f g : Space → ℝ} (hf : Integrable f) (hg : Integrable g)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) : Integrable (pair f g) := by
  let k := (Metric.ball (0:Space) 1).indicator (coulombHalf 0)
  have hi : Integrable k := (coulombBall_int 0 1).integrable_indicator Metric.isOpen_ball.measurableSet
  have hp : Integrable (fun z : PairSpace => |f z.1| * k (z.2-z.1)) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hf.abs.mul_prod hi)
  have hm : Measurable (fun z : PairSpace => coulombHalf z.1 z.2) := by
    unfold coulombHalf
    fun_prop
  have hj : AEStronglyMeasurable (pair f g) :=
    (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul hg.aestronglyMeasurable.comp_snd
  apply ((hf.abs.mul_prod hg.abs).add (hp.mul_const B)).mono' hj
  refine .of_forall fun ⟨x,y⟩ => ?_
  change ‖coulombHalf x y * f x * g y‖ ≤ |f x| * |g y| + |f x| * k (y-x) * B
  have hk : 0 ≤ coulombHalf x y := by unfold coulombHalf; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk, mul_comm (coulombHalf _ _)]
  by_cases h : y-x ∈ Metric.ball (0:Space) 1
  · have he : k (y-x) = coulombHalf x y := by
      simp [k,h,coulombHalf]
    rw [he]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left (hb y) (by positivity))
  · have h1 : 1 ≤ ‖x-y‖ := by simpa [Metric.mem_ball,norm_sub_rev y x] using h
    have h2 : coulombHalf x y ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    simp only [k, indicator_of_notMem h, mul_zero, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) h2) (abs_nonneg _)

private theorem drop_bound (m R : ℝ) :
    ∃ B : ℝ, ∀ x, |drop m R x| ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn
    (show Continuous (fun x : Space => coeff m R * (1-‖x‖/R)^6) by fun_prop).continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases h : x ∈ Metric.ball (0:Space) R
  · rw [drop, radialBall, indicator_of_mem h]
    exact (hC x (Metric.ball_subset_closedBall h)).trans (le_max_left ..)
  · simp [drop,radialBall,h]

private theorem core_pair {f : Space → ℝ} (hf : Integrable f) :
    Integrable (pair f coreDensity) :=
  pair_int hf core_integrable (drop_bound _ _).choose_spec

private theorem halo_pair {f : Space → ℝ} (hf : Integrable f) :
    Integrable (pair f haloDensity) :=
  pair_int hf halo_integrable (fun y => (drop_bound _ _).choose_spec (y-center))

private def dilation (x : Space) := center + (10000:ℝ) • x

private theorem dilate (f : Space → ℝ) :
    (∫ x, f x) = 10000^3 * ∫ x, f (dilation x) := by
  unfold dilation
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => f (center+x)) 10000 (hR := by norm_num),
    integral_add_left_eq_self]
  norm_num [Space, smul_eq_mul]
  ring

private theorem halo_dilate (x : Space) :
    haloDensity (dilation x) = (149/151/10000^3) * coreDensity x := by
  have h : (10000:ℝ) • x ∈ Metric.ball (0:Space) 10000 ↔ x ∈ Metric.ball (0:Space) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    norm_num
  unfold haloDensity coreDensity dilation drop radialBall
  rw [add_sub_cancel_left]
  by_cases hx : x ∈ Metric.ball (0:Space) 1
  · rw [indicator_of_mem (h.mpr hx), indicator_of_mem hx, norm_smul]
    norm_num [coeff]
    ring
  · rw [indicator_of_notMem (mt h.mp hx), indicator_of_notMem hx, mul_zero]

theorem halo_energy :
    (∫ x, ∫ y, coulombHalf x y * haloDensity x * haloDensity y) =
      (149/151)^2 / 10000 * Dcore := by
  have h (x y : Space) : coulombHalf (dilation x) (dilation y) = coulombHalf x y / 10000 := by
    simp only [dilation, coulombHalf, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    norm_num [div_eq_mul_inv,mul_inv_rev]
    ring
  have he (x y : Space) :
      coulombHalf (dilation x) (dilation y) * haloDensity (dilation x) * haloDensity (dilation y) =
      ((149/151)^2/10000^7) * (coulombHalf x y * coreDensity x * coreDensity y) := by
    rw [h, halo_dilate, halo_dilate]
    ring
  rw [dilate (fun x => ∫ y, coulombHalf x y * haloDensity x * haloDensity y)]
  simp_rw [fun x => dilate (fun y => coulombHalf (dilation x) y * haloDensity (dilation x) * haloDensity y),
    he, integral_const_mul]
  unfold Dcore
  ring

private theorem core_form : coreDensity =
    radialBall 1 (fun r => coeff (151/150) 1 * (1-r)^6) := by
  simp [coreDensity,drop]

private theorem halo_outside (x : Space) (hx : x ∈ Metric.ball (0:Space) 1) :
    (∫ y, coulombHalf x y * haloDensity y) = (149/150) * coulombHalf center x := by
  have hc : ‖center‖ = 10002 := by simp [center]
  have h : (10000:ℝ) ≤ ‖x-center‖ := by
    simp only [Metric.mem_ball, dist_zero_right] at hx
    linarith [norm_sub_norm_le center x, norm_sub_rev center x]
  let g := drop (149/150) 10000
  have hg : (∫ y, g y) = 149/150 := by
    rw [← integral_sub_right_eq_self g center]
    exact halo_mass
  have he (y : Space) : coulombHalf x y * haloDensity y =
      (fun z => coulombHalf (x-center) z * g z) (y-center) := by
    simp [g,haloDensity,coulombHalf]
  simp_rw [he]
  rw [integral_sub_right_eq_self (fun z => coulombHalf (x-center) z * g z) center]
  unfold g drop
  rw [newton_outside _ (by fun_prop) (by norm_num) h]
  change (∫ y, g y) / _ = _
  rw [hg,coulombHalf,norm_sub_rev center x]
  ring

theorem newton_cross :
    (∫ x, ∫ y, coulombHalf x y * coreDensity x * haloDensity y) =
      (151/150)*(149/150)/(2*10002) := by
  have he (x : Space) : (∫ y, coulombHalf x y * coreDensity x * haloDensity y) =
      (149/150) * (coulombHalf center x * coreDensity x) := by
    simp_rw [mul_comm (coulombHalf x _) (coreDensity x), mul_assoc, integral_const_mul]
    by_cases hx : x ∈ Metric.ball (0:Space) 1
    · rw [halo_outside x hx]; ring
    · simp [core_form,radialBall,hx]
  have hc : ‖center‖ = 10002 := by simp [center]
  simp_rw [he,integral_const_mul]
  rw [core_form,newton_outside center (by fun_prop) one_pos (by linarith), ← core_form,core_mass,hc]
  norm_num

theorem cloud_hartree :
    Integrable (hartreePair cloudDensity) ∧
    (∫ z, hartreePair cloudDensity z) = 585057824384113/382576500000000 := by
  let c := pair coreDensity coreDensity
  let h := pair haloDensity haloDensity
  let d := pair coreDensity haloDensity
  have ic : Integrable c := core_pair core_integrable
  have ih : Integrable h := halo_pair halo_integrable
  have id : Integrable d := halo_pair core_integrable
  have is : Integrable (fun z : PairSpace => d z.swap) := id.swap
  have ics : Integrable (fun z => c z + h z) := ic.add ih
  have ids : Integrable (fun z => d z + d z.swap) := id.add is
  have he : hartreePair cloudDensity = fun z => (c z + h z) + (d z + d z.swap) := by
    funext z
    simp only [hartreePair, cloudDensity, c,h,d,pair,coulombHalf, Prod.fst_swap,Prod.snd_swap,
      norm_sub_rev z.2 z.1]
    ring
  rw [he]
  refine ⟨ics.add ids, ?_⟩
  have ec : ∫ z, c z = Dcore := integral_prod c ic
  have eh : ∫ z, h z = (149/151)^2/10000 * Dcore := (integral_prod h ih).trans halo_energy
  have ed : ∫ z, d z = (151/150)*(149/150)/(2*10002) := (integral_prod d id).trans newton_cross
  rw [integral_add ics ids, integral_add ic ih, integral_add id is,
    show (∫ z : PairSpace, d z.swap) = ∫ z, d z from integral_prod_swap d, ec,eh,ed,core_energy]
  norm_num

private def primitiveU (r : ℝ) :=
  -448 * ((1-r)^10/10 - (1-r)^9/4 + 3*(1-r)^8/16 - (1-r)^7/28)

private theorem tangent_int (a b : ℝ) :
    (∫ r in a..b, r^2 * (tangentPrice (3/4) r * (1-r)^6)) =
    (primitiveU b - primitiveU a)/252 := by
  have hd (r : ℝ) : HasDerivAt (fun t => primitiveU t / 252)
      (r^2 * (tangentPrice (3/4) r * (1-r)^6)) r := by
    have d := (hasDerivAt_id' r).const_sub 1
    convert! ((((((d.pow 10).div_const 10).sub ((d.pow 9).div_const 4)).add
      (((d.pow 8).const_mul 3).div_const 16)).sub ((d.pow 7).div_const 28)).const_mul
        (-448)).div_const 252 using 1
    unfold tangentPrice
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (by
    apply Continuous.intervalIntegrable
    unfold tangentPrice
    fun_prop)]
  ring

private theorem core_test (v : ℝ → ℝ) :
    (fun x => v ‖x‖ * coreDensity x) =
    radialBall 1 (fun t => coeff (151/150) 1 * (v t * (1-t)^6)) := by
  funext x
  rw [core_form]
  unfold radialBall
  by_cases hx : x ∈ Metric.ball (0:Space) 1
  · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
  · simp [hx]

theorem core_mean :
    (∫ x, tangentPrice (3/4) ‖x‖ * coreDensity x) = (151/150)*(4/5) := by
  rw [core_test, radialBall_integral _ one_pos]
  simp_rw [mul_left_comm (_^2) (coeff _ _), intervalIntegral.integral_const_mul, tangent_int]
  norm_num [coeff,primitiveU]
  field_simp
  norm_num

theorem core_negative_mean :
    (∫ x, max 0 (-tangentPrice (3/4) ‖x‖) * coreDensity x) = (151/150)*(13/163840) := by
  let F (r : ℝ) := r^2 * (max 0 (-tangentPrice (3/4) r) * (1-r)^6)
  have hc : Continuous F := by unfold F tangentPrice; fun_prop
  have e : EqOn F (fun _ => 0) (uIcc 0 (3/4)) := by
    rw [uIcc_of_le (by norm_num)]
    intro r hr
    have h : 0 ≤ tangentPrice (3/4) r := div_nonneg (sub_nonneg.mpr hr.2) (sq_nonneg _)
    simp [F,max_eq_left (neg_nonpos.mpr h)]
  have e' : EqOn F (fun r => -(r^2 * (tangentPrice (3/4) r * (1-r)^6))) (uIcc (3/4) 1) := by
    rw [uIcc_of_le (by norm_num)]
    intro r hr
    have h : tangentPrice (3/4) r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hr.1) (sq_nonneg _)
    simp [F,max_eq_right (neg_nonneg.mpr h)]
  rw [core_test (fun r => max 0 (-tangentPrice (3/4) r)), radialBall_integral _ one_pos]
  simp_rw [mul_left_comm (_^2) (coeff _ _), intervalIntegral.integral_const_mul]
  change 4*Real.pi*(coeff (151/150) 1 * ∫ t in (0:ℝ)..1, F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (3/4))
    (hc.intervalIntegrable (3/4) 1), intervalIntegral.integral_congr e,
    intervalIntegral.integral_congr e',intervalIntegral.integral_neg,tangent_int]
  norm_num [primitiveU,coeff]
  field_simp
  norm_num

-- Radial moment calculation from TwoDropletMoments, now used in the lower direction.
private theorem iInt : (∫ r in (0:ℝ)..1, r^2*(1-r)^8) = 1/495 := by
  let F (r : ℝ) := -(1-r)^9 / 9 + (1-r)^10 / 5 - (1-r)^11 / 11
  have hd (r : ℝ) : HasDerivAt F (r^2*(1-r)^8) r := by
    have d := (hasDerivAt_id' r).const_sub 1
    convert! ((((d.pow 9).neg.div_const 9).add ((d.pow 10).div_const 5)).sub
      ((d.pow 11).div_const 11)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((by fun_prop : Continuous (fun r : ℝ => r^2*(1-r)^8)).intervalIntegrable ..)]
  norm_num [F]

private theorem scaleInt (f : ℝ → ℝ) (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ t in (0:ℝ)..R, t^2 * (c*f (t/R))) = c * R^3 * ∫ t in (0:ℝ)..1, t^2*f t := by
  have h (t : ℝ) : t^2 * (c*f (t/R)) =
      c*R^2*((fun z => z^2*f z) (t*R⁻¹)) := by
    simp only [div_eq_mul_inv]
    field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right
    (fun z => z^2*f z) (inv_ne_zero hR.ne'), zero_mul, mul_inv_cancel₀ hR.ne',
    inv_inv, smul_eq_mul]
  ring

private theorem drop_moment {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    Integrable (fun x => drop m R x ^ (4/3:ℝ)) ∧
    (∫ x, drop m R x ^ (4/3:ℝ)) = 4*Real.pi * (coeff m R ^ (4/3:ℝ) * R^3 * (1/495)) := by
  have e : (fun x => drop m R x ^ (4/3:ℝ)) =
      radialBall R (fun r => coeff m R ^ (4/3:ℝ) * (1-r/R)^8) := by
    funext x
    unfold drop radialBall
    by_cases hx : x ∈ Metric.ball (0:Space) R
    · rw [indicator_of_mem hx, indicator_of_mem hx, Real.mul_rpow (by unfold coeff; positivity)
        (by positivity)]
      have h : 0 ≤ 1-‖x‖/R := sub_nonneg.mpr ((div_le_one hR).2
        (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hx).le))
      rw [← Real.rpow_natCast_mul h]
      norm_num
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, Real.zero_rpow (by norm_num)]
  rw [e]
  refine ⟨radialBall_integrable (by fun_prop) _, ?_⟩
  rw [radialBall_integral _ hR, scaleInt (fun t => (1-t)^8) _ hR, iInt]

private theorem drop_moment_cube {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    (∫ x, drop m R x ^ (4/3:ℝ)) ^ 3 = (252*m)^4/(4*Real.pi*495^3*R^3) := by
  rw [(drop_moment hm hR).2, mul_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast (by unfold coeff; positivity : 0 ≤ coeff m R)]
  norm_num [coeff]
  field_simp
  ring

theorem cloud_cube_lower : (2717985/1000000:ℝ) ≤ Icloud^3 := by
  let J (m R : ℝ) := ∫ x, drop m R x ^ (4/3:ℝ)
  have jc := drop_moment (by norm_num : (0:ℝ) < 151/150) one_pos
  have jh := drop_moment (by norm_num : (0:ℝ) < 149/150) (by norm_num : (0:ℝ) < 10000)
  have e : Icloud = J (151/150) 1 + J (149/150) 10000 := by
    have h (x : Space) : cloudDensity x ^ (4/3:ℝ) =
        coreDensity x ^ (4/3:ℝ) + haloDensity x ^ (4/3:ℝ) := by
      rcases core_halo_disjoint x with h | h <;>
        simp [cloudDensity, h, Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
    unfold Icloud
    simp_rw [h]
    erw [integral_add jc.1 (jh.1.comp_sub_right center)]
    exact congrArg (J (151/150) 1 + ·)
      (integral_sub_right_eq_self (fun y => drop (149/150) 10000 y ^ (4/3:ℝ)) center)
  have c : 0 < J (151/150) 1 := by unfold J; rw [jc.2]; unfold coeff; positivity
  have d : 0 < J (149/150) 10000 := by unfold J; rw [jh.2]; unfold coeff; positivity
  have h : J (151/150) 1 * (982/10000000) ≤ J (149/150) 10000 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) d.le
    unfold J
    rw [mul_pow, drop_moment_cube (by norm_num) (by norm_num),
      drop_moment_cube (by norm_num) (by norm_num)]
    field_simp
    norm_num
  rw [e]
  calc
    _ ≤ (J (151/150) 1 * (1+982/10000000))^3 := by
      unfold J
      rw [mul_pow, drop_moment_cube (by norm_num) (by norm_num)]
      field_simp
      linarith [Real.pi_lt_d20]
    _ ≤ _ := by gcongr; linarith

theorem gauge_lt_cPS : (1092011/1000000:ℝ) < 1174/1000 * diracConstant := by
  have h : ((6 / Real.pi) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 6 / Real.pi := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := 6 / Real.pi)
      (by positivity) (by decide : 3 ≠ 0)
  apply lt_of_pow_lt_pow_left₀ 3 (by unfold diracConstant; positivity)
  unfold diracConstant
  rw [mul_pow, mul_pow, h]
  field_simp
  linarith [Real.pi_lt_d6]

private theorem core_on_ball :
    (Metric.ball (0:Space) 1).indicator cloudDensity = coreDensity := by
  funext x
  by_cases hx : x ∈ Metric.ball (0:Space) 1
  · have hc : ‖center‖ = 10002 := by simp [center]
    have hn : x-center ∉ Metric.ball (0:Space) 10000 := by
      simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
      linarith [norm_sub_norm_le center x, norm_sub_rev x center]
    simp [hx,cloudDensity,haloDensity,drop,radialBall,hn]
  · simp [hx,coreDensity,drop,radialBall]

theorem cloud_dominated_upper {N : ℕ} (γ : FiniteRankRDM N)
    (hρ : density γ ≤ᵐ[volume] cloudDensity) :
    exchangeMagnitude γ ≤ 149256799190403553/97939584000000000 := by
  have hu : Integrable (fun x => tangentPrice (3/4) ‖x‖ *
      (Metric.ball (0:Space) 1).indicator cloudDensity x) := by
    rw [core_on_ball,core_test]
    exact radialBall_integrable (by unfold tangentPrice; fun_prop) 1
  have h := core_tangent_upper γ hρ (core_integrable.add halo_integrable)
    cloud_hartree.1 Metric.isOpen_ball.measurableSet (by norm_num : (0:ℝ) < 3/4) hu
  rw [core_on_ball,cloud_hartree.2,core_mass,core_mean,core_negative_mean] at h
  exact h.trans_eq (by norm_num)

private theorem strict_upper :
    (149256799190403553/97939584000000000:ℝ) < 1092011/1000000 * Icloud := by
  apply lt_of_pow_lt_pow_left₀ 3 (mul_nonneg (by norm_num) two_droplet_moments.2.2.1.le)
  rw [mul_pow]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left cloud_cube_lower (by positivity))

theorem two_droplet_upper {N : ℕ} (γ : FiniteRankRDM N)
    (hρ : density γ =ᵐ[volume] cloudDensity) :
    exchangeMagnitude γ < 1092011/1000000 * Icloud ∧
    1092011/1000000 * Icloud < (1174/1000 * diracConstant) * Icloud :=
  ⟨(cloud_dominated_upper γ hρ.le).trans_lt strict_upper,
   mul_lt_mul_of_pos_right gauge_lt_cPS two_droplet_moments.2.2.1⟩

-- Every spectral section is dominated by the same cloud. Its density
-- need not have mass two. Fatou is applied only to the exchange kernels.
theorem two_droplet_upper_countable (γ : CountableFiniteTraceRDM)
    (hρ : countableDensity γ =ᵐ[volume] cloudDensity) :
    countableExchangeMagnitude γ < ENNReal.ofReal (1092011/1000000 * Icloud) ∧
    ENNReal.ofReal (1092011/1000000 * Icloud) <
      ENNReal.ofReal (1174/1000 * diracConstant * Icloud) := by
  let E (m : ℕ) (z : PairSpace) := ENNReal.ofReal (coulombHalf z.1 z.2 *
    exchangeHole (traceSection γ m) z.1 z.2)
  have hm (m) : AEMeasurable (E m) :=
    ((show Measurable (fun z : PairSpace => coulombHalf z.1 z.2) by
      unfold coulombHalf; fun_prop).aemeasurable.mul
        (exchangeHole_integrable (traceSection γ m)).aemeasurable).ennreal_ofReal
  have hle (m) : ∫⁻ z, E m z ≤ ENNReal.ofReal (149256799190403553/97939584000000000) := by
    have hd : density (traceSection γ m) ≤ᵐ[volume] cloudDensity := by
      filter_upwards [countable_density_convergence γ,hρ] with x hx h
      exact (ge_of_tendsto hx.2 ((eventually_ge_atTop m).mono fun _ he => hx.1 he)).trans_eq h
    have hi := exchange_energy_integrable _ hd cloud_hartree.1
    unfold E
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z =>
      mul_nonneg (by unfold coulombHalf; positivity) (exchangeHole_nonneg _ _ _)),
      show (∫ z : PairSpace, coulombHalf z.1 z.2 * exchangeHole (traceSection γ m) z.1 z.2) =
        exchangeMagnitude (traceSection γ m) from integral_prod _ hi]
    exact ENNReal.ofReal_le_ofReal (cloud_dominated_upper _ hd)
  have hc := two_droplet_moments.2.2.1
  have hp : 0 < 1092011/1000000 * Icloud := by positivity
  have hps := mul_lt_mul_of_pos_right gauge_lt_cPS hc
  refine ⟨lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hp).2 strict_upper),
    (ENNReal.ofReal_lt_ofReal_iff (hp.trans hps)).2 hps⟩
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hm).trans
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (.of_forall hle))))
  apply lintegral_mono_ae
  filter_upwards [countable_exchangeHole_convergence γ] with z hz
  exact (ENNReal.tendsto_ofReal (hz.const_mul (coulombHalf z.1 z.2))).liminf_eq.symm.le

end PerdewSunSchurPSD.TwoDroplet
