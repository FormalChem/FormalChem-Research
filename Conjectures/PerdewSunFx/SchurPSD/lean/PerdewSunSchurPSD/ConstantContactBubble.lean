import PerdewSunSchurPSD.ConstantContactProjection
import PerdewSunSchurPSD.TwoDropletMoments
import PerdewSunSchurPSD.M2UniformCertified

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory Filter Topology
noncomputable section
namespace PerdewSunSchurPSD.ConstantContact
open TwoDroplet

def sharpConst (M : ℝ) : ℝ := 2/3 * (4*M/Real.sqrt Real.pi)^(2/3:ℝ)

structure Density (M : ℝ) (ρ : Space → ℝ) : Prop where
  nn : ∀ x, 0 ≤ ρ x
  int : Integrable ρ
  mass : (∫ x, ρ x) = M
  moment : Integrable (fun x => ρ x^(4/3:ℝ))
  pos : 0 < ∫ x, ρ x^(4/3:ℝ)

def prices (ρ : Space → ℝ) : Set ℝ :=
  {v | ∃ F μ c, AdmissibleFormPrice ρ F μ c ∧ formCost ρ F μ c = v}

def zeroResidualCosts (M : ℝ) : Set ℝ :=
  {v | ∃ ρ, Density M ρ ∧ (prices ρ).Nonempty ∧ sInf (prices ρ) = v}

theorem prices_bddBelow (ρ : Space → ℝ) : BddBelow (prices ρ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_,_,_,h,rfl⟩
  exact formCost_nonneg h

private structure Localized (g : Space → ℝ) : Prop where
  int : Integrable g
  bdd : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |g x| ≤ L
  supp : ∃ R : ℝ, ∀ x, g x ≠ 0 → ‖x‖ < R

private theorem local_ball {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    Localized (radialBall R f) := by
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn
    (hf.comp continuous_norm).continuousOn
  refine ⟨radialBall_integrable hf R, ⟨max L 0, le_max_right .., fun x => ?_⟩,
    ⟨R, fun x hx => ?_⟩⟩
  · by_cases hx : x ∈ Metric.ball (0:Space) R
    · rw [radialBall,Set.indicator_of_mem hx]
      exact (hL x (Metric.ball_subset_closedBall hx)).trans (le_max_left ..)
    · simp [radialBall,hx]
  · by_contra hn
    apply hx
    simp [radialBall,Metric.mem_ball,hn]

private theorem Localized.shift {g : Space → ℝ} (hg : Localized g) (c : Space) :
    Localized (fun x => g (x-c)) := by
  obtain ⟨L,hl,hb⟩ := hg.bdd
  obtain ⟨R,hr⟩ := hg.supp
  refine ⟨hg.int.comp_sub_right c, ⟨L,hl,fun x => hb _⟩,R+‖c‖, fun x hx => ?_⟩
  linarith [hr (x-c) hx,norm_sub_norm_le x c]

private theorem Localized.add {f g : Space → ℝ} (hf : Localized f) (hg : Localized g) :
    Localized (fun x => f x + g x) := by
  obtain ⟨L,hl,hb⟩ := hf.bdd
  obtain ⟨K,hk,hc⟩ := hg.bdd
  obtain ⟨R,hr⟩ := hf.supp
  obtain ⟨S,hs⟩ := hg.supp
  refine ⟨hf.int.add hg.int,⟨L+K,add_nonneg hl hk,fun x =>
    (abs_add_le _ _).trans (add_le_add (hb x) (hc x))⟩,max R S,fun x hx => ?_⟩
  by_cases h : f x = 0
  · exact (hs x (by simpa [h] using hx)).trans_le (le_max_right ..)
  · exact (hr x h).trans_le (le_max_left ..)

private theorem Localized.moment {g : Space → ℝ} (hg : Localized g) (hn : ∀ x, 0 ≤ g x) :
    Integrable (fun x => g x^(4/3:ℝ)) := by
  obtain ⟨L,_,hb⟩ := hg.bdd
  have hm : AEStronglyMeasurable (a g) volume :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable
      hg.int.aestronglyMeasurable
  have he (x : Space) : g x^(4/3:ℝ) = a g x * g x := by
    unfold a
    rw [show (4/3:ℝ) = 1/3+1 by norm_num,Real.rpow_add_of_nonneg (hn x) (by norm_num) (by norm_num),Real.rpow_one]
  simp_rw [he]
  exact hg.int.bdd_mul hm (c := L^(1/3:ℝ)) (.of_forall fun x => by
    unfold a
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn x) (1/3:ℝ))]
    exact Real.rpow_le_rpow (hn x) ((le_abs_self _).trans (hb x)) (by norm_num))

private theorem local_density {ρ : Space → ℝ} {M : ℝ} (hM : 0 < M) (hg : Localized ρ)
    (hn : ∀ x, 0 ≤ ρ x) (he : (∫ x, ρ x) = M) : Density M ρ := by
  have hi := hg.moment hn
  have hp (x : Space) : 0 ≤ ρ x^(4/3:ℝ) := Real.rpow_nonneg (hn x) _
  refine ⟨hn,hg.int,he,hi,lt_of_le_of_ne (integral_nonneg hp) ?_⟩
  intro hz
  have h0 := (integral_eq_zero_iff_of_nonneg hp hi).1 hz.symm
  have hu : ρ =ᵐ[volume] 0 := by
    filter_upwards [h0] with x hx
    by_contra ha
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hn x) (Ne.symm ha)) (4/3:ℝ)).ne' hx
  exact hM.ne' (he.symm.trans ((integral_eq_zero_iff_of_nonneg hn hg.int).2 hu))

private def cut (T : ℝ) := (Metric.ball (0:Space) T).indicator (coulombHalf 0)

private theorem cut_int (T : ℝ) : Integrable (cut T) :=
  (coulombBall_int 0 T).integrable_indicator Metric.isOpen_ball.measurableSet

private theorem cut_nn (T : ℝ) (x : Space) : 0 ≤ cut T x :=
  Set.indicator_nonneg (fun _ _ => by unfold coulombHalf; positivity) _

private theorem cut_eq {T : ℝ} {x y : Space} (h : ‖x-y‖ < T) :
    cut T (y-x) = coulombHalf x y := by
  have hm : y-x ∈ Metric.ball (0:Space) T := by simpa [Metric.mem_ball,norm_sub_rev y x] using h
  rw [cut, Set.indicator_of_mem hm]
  simp [coulombHalf]

private theorem pair_int {g f : Space → ℝ} (hg : Localized g) (hf : Localized f) :
    Integrable (fun z : PairSpace => coulombHalf z.1 z.2 * (g z.1 * f z.2)) := by
  obtain ⟨L,_,hb⟩ := hf.bdd
  obtain ⟨R,hr⟩ := hg.supp
  obtain ⟨S,hs⟩ := hf.supp
  have hi : Integrable (fun z : PairSpace => g z.1 * cut (R+S) (z.2-z.1)) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
      (hg.int.mul_prod (cut_int _))
  have hm : AEStronglyMeasurable (fun z : PairSpace => f z.2) volume :=
    hf.int.aemeasurable.comp_snd.aestronglyMeasurable
  refine (hi.bdd_mul hm (c := L) (.of_forall fun z => hb z.2)).congr (.of_forall fun z => ?_)
  by_cases hx : g z.1 = 0
  · simp [hx]
  by_cases hy : f z.2 = 0
  · simp [hy]
  have h := (norm_sub_le z.1 z.2).trans_lt (add_lt_add (hr _ hx) (hs _ hy))
  dsimp only
  rw [cut_eq h]
  ring

/- An independent finite ceiling for each bounded, compactly supported witness.
On its support K agrees with the full kernel. Integrating 2uv ≤ u² + v²
against this cut-off kernel bounds the zero-price form without HLS. -/
private theorem local_prices {M : ℝ} {ρ : Space → ℝ} (hr : Density M ρ) (hg : Localized ρ) :
    (prices ρ).Nonempty := by
  obtain ⟨R,hR⟩ := hg.supp
  obtain ⟨L,hL,hb⟩ := hg.bdd
  let K := cut (R+R)
  let A := L^(1/3:ℝ)
  have ha (x : Space) : 0 ≤ a ρ x := Real.rpow_nonneg (hr.nn x) _
  have hh (x : Space) : a ρ x ≤ A :=
    Real.rpow_le_rpow (hr.nn x) ((le_abs_self _).trans (hb x)) (by norm_num)
  have hk : 0 ≤ ∫ z, K z := integral_nonneg (cut_nn _)
  let c := A^2 * ∫ z, K z
  refine ⟨_,fun _ _ => 0,0,c,zero_screen hr.nn hr.int hr.moment hr.pos
    (mul_nonneg (sq_nonneg _) hk) ?_, rfl⟩
  intro f hf
  let D (z : PairSpace) := f z.1 ^ 2 * K (z.2-z.1)
  have hd : Integrable D := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
    (hf.square.mul_prod (cut_int _))
  have hs : Integrable (fun z : PairSpace => D z.swap) := hd.swap
  have he : (∫ z, D z) = (∫ x, f x ^ 2) * ∫ z, K z := by
    rw [show (∫ z, D z) = ∫ x, ∫ y, D (x,y) from integral_prod _ hd]
    simp only [D,integral_const_mul,integral_sub_right_eq_self,integral_mul_const]
  rw [energy_eq_pair hf.energy]
  have bound (z : PairSpace) :
      kernelPair coulombHalf (charge ρ f) z ≤ A^2/2 * (D z + D z.swap) := by
    have nn (w : PairSpace) : 0 ≤ D w := mul_nonneg (sq_nonneg _) (cut_nn ..)
    have pos := mul_nonneg (show 0 ≤ A^2/2 by positivity) (add_nonneg (nn z) (nn z.swap))
    by_cases hx : ρ z.1 = 0
    · simpa [kernelPair,charge,a,hx,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using pos
    by_cases hy : ρ z.2 = 0
    · simpa [kernelPair,charge,a,hy,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using pos
    have hxy := (norm_sub_le z.1 z.2).trans_lt (add_lt_add (hR _ hx) (hR _ hy))
    have hyx : ‖z.2-z.1‖ < R+R := by rwa [norm_sub_rev]
    have h₁ : charge ρ f z.1 * charge ρ f z.2 ≤ A^2/2 * (f z.1^2+f z.2^2) := by
      have hu (x : Space) : (charge ρ f x)^2 ≤ A^2 * (f x)^2 := by
        rw [charge,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha x) (hh x) _) (sq_nonneg _)
      linarith only [hu z.1,hu z.2,sq_nonneg (charge ρ f z.1 - charge ρ f z.2)]
    dsimp [kernelPair,D,K]
    rw [cut_eq hxy,cut_eq hyx, show coulombHalf z.2 z.1 = coulombHalf z.1 z.2 by
      unfold coulombHalf; rw [norm_sub_rev]]
    linarith only [mul_le_mul_of_nonneg_left h₁ (by unfold coulombHalf; positivity :
      0 ≤ coulombHalf z.1 z.2)]
  apply (integral_mono (show Integrable (kernelPair coulombHalf (charge ρ f)) volume from hf.energy)
    (show Integrable (fun z : PairSpace => A^2/2 * (D z+D z.swap)) volume from
      (hd.add hs).const_mul _) bound).trans_eq
  rw [integral_const_mul,integral_add hd hs,
    show (∫ z : PairSpace, D z.swap) = ∫ z, D z from integral_prod_swap D, he]
  unfold c
  ring

private theorem pair_eq (g f : Space → ℝ) (hg : Localized g) (hf : Localized f) :
    coulombPair g f = ∫ x, g x * ∫ y, coulombHalf x y * f y := by
  unfold coulombPair
  erw [integral_prod _ (pair_int hg hf)]
  simp_rw [mul_left_comm (coulombHalf _ _) (g _), integral_const_mul]

private theorem pair_swap {g f : Space → ℝ} (hg : Localized g) (hf : Localized f) :
    coulombPair g f = coulombPair f g := by
  rw [pair_eq g f hg hf,pair_eq f g hf hg]
  simp_rw [← integral_const_mul]
  have hi : Integrable (fun z : PairSpace => g z.1 * (coulombHalf z.1 z.2 * f z.2)) := by
    simp_rw [mul_left_comm (g _) (coulombHalf _ _)]
    exact pair_int hg hf
  rw [integral_integral_swap (f := fun x y => g x * (coulombHalf x y * f y)) hi]
  apply integral_congr_ae
  refine .of_forall fun x => integral_congr_ae (.of_forall fun y => ?_)
  dsimp [coulombHalf]
  rw [norm_sub_rev]
  ring

private theorem energy_add {g f : Space → ℝ} (hg : Localized g) (hf : Localized f) :
    coulombEnergy (fun x => g x + f x) =
      coulombEnergy g + 2*coulombPair g f + coulombEnergy f := by
  have e (p : Space → ℝ) (hp : Localized p) : coulombEnergy p = coulombPair p p :=
    energy_eq_pair (pair_int hp hp)
  have a₁ := pair_int hg hg
  have a₂ := pair_int hg hf
  have a₃ := pair_int hf hg
  have a₄ := pair_int hf hf
  rw [e _ (hg.add hf), e g hg,e f hf,show 2*coulombPair g f =
    coulombPair g f + coulombPair f g by rw [pair_swap hg hf]; ring]
  unfold coulombPair
  erw [← integral_add a₂ a₃,← integral_add a₁ (a₂.add a₃),
    ← integral_add (a₁.add (a₂.add a₃)) a₄]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp only [Pi.add_apply]
  ring

private theorem energy_shift (g : Space → ℝ) (z : Space) :
    coulombEnergy (fun x => g (x-z)) = coulombEnergy g := by
  have e (x y : Space) : coulombHalf x y = coulombHalf (x-z) (y-z) := by
    simp [coulombHalf]
  unfold coulombEnergy
  have h (x : Space) : (∫ y, coulombHalf x y * g (x-z) * g (y-z)) =
      ∫ y, coulombHalf (x-z) y * g (x-z) * g y := by
    simp_rw [e x]
    exact integral_sub_right_eq_self (fun y => coulombHalf (x-z) y * g (x-z) * g y) z
  simp_rw [h]
  exact integral_sub_right_eq_self (fun x => ∫ y, coulombHalf x y * g x * g y) z

private def axis (d : ℝ) : Space := EuclideanSpace.single (0 : Fin 3) d
private theorem axis_norm {d : ℝ} (hd : 0 ≤ d) : ‖axis d‖ = d := by
  simp [axis,abs_of_nonneg hd]

private theorem separated_pair {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (z : Space)
    (hz : R+S ≤ ‖z‖) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    coulombPair (radialBall R f) (fun x => radialBall S g (x-z)) =
      (∫ x, radialBall R f x) * (∫ y, radialBall S g y) / (2*‖z‖) := by
  have e (x : Space) :
      radialBall R f x * (∫ y, coulombHalf x y * radialBall S g (y-z)) =
      (∫ y, radialBall S g y) * (coulombHalf z x * radialBall R f x) := by
    by_cases hx : x ∈ Metric.ball (0:Space) R
    · have he : (∫ y, coulombHalf x y * radialBall S g (y-z)) =
          ∫ y, coulombHalf (x-z) y * radialBall S g y := by
        have hh (y : Space) : coulombHalf x y = coulombHalf (x-z) (y-z) := by simp [coulombHalf]
        simp_rw [hh]
        exact integral_sub_right_eq_self (fun y => coulombHalf (x-z) y * radialBall S g y) z
      simp only [Metric.mem_ball,dist_zero_right] at hx
      rw [he,newton_outside (x-z) hg hS (by
        rw [norm_sub_rev]; linarith [norm_sub_norm_le z x]),coulombHalf,norm_sub_rev z x]
      ring
    · simp [radialBall,hx]
  rw [pair_eq _ _ (local_ball hf _) ((local_ball hg _).shift z)]
  simp_rw [e]
  rw [integral_const_mul,newton_outside z hf hR (by linarith)]
  ring

private def root (r : ℝ) := Real.sqrt (1+r^2)
private theorem root_pos (r : ℝ) : 0 < root r := by unfold root; positivity
private theorem root_sq (r : ℝ) : root r ^2 = 1+r^2 := Real.sq_sqrt (by positivity)
private theorem root_cont : Continuous root := by unfold root; fun_prop
private theorem root_deriv (r : ℝ) : HasDerivAt root (r / root r) r := by
  convert! (((hasDerivAt_id' r).pow 2).const_add 1).sqrt (by dsimp; positivity) using 1
  unfold root
  norm_num
  ring

/-- Truncated squared norm of the core trial. -/
def bubbleNorm (R : ℝ) := 4*Real.pi * (Real.arctan R / 8 - R*(1-R^2)/(8*(1+R^2)^2))
private def Q (R : ℝ) := R^3 / (3*root R^3)
private def massQ (b R : ℝ) := 4*Real.pi*b*Q R
private def E (b R : ℝ) := 2*Real.pi*b^2/3 * (bubbleNorm R - 4*Real.pi*Q R/root R^3)
def V₀ : ℝ := 4*Real.pi/3
private theorem Vpos : 0 < V₀ := by unfold V₀; positivity

private theorem norm_int (R : ℝ) : (∫ r in (0:ℝ)..R, r^2/root r^6) =
    Real.arctan R/8 - R*(1-R^2)/(8*(1+R^2)^2) := by
  let G r := Real.arctan r / 8 - r*(1-r^2)/(8*(1+r^2)^2)
  have hd (r : ℝ) : HasDerivAt G (r^2/root r^6) r := by
    have d := hasDerivAt_id' r
    have h : 0 < 1+r^2 := by positivity
    convert! (d.arctan.div_const 8).sub ((d.mul ((d.pow 2).const_sub 1)).div
      ((((d.pow 2).const_add 1).pow 2).const_mul 8) (by dsimp; positivity)) using 1
    rw [show root r^6 = (1+r^2)^3 by rw [← root_sq]; ring]
    norm_num
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((show Continuous (fun r : ℝ => r^2/root r^6) from
      (by fun_prop : Continuous (fun r : ℝ => r^2)).div (root_cont.pow _) fun r =>
        pow_ne_zero _ (root_pos r).ne').intervalIntegrable ..)]
  simp [G]

private theorem inner_int (R : ℝ) : (∫ r in (0:ℝ)..R, r^2/root r^5) = Q R := by
  have hd (r : ℝ) : HasDerivAt Q (r^2/root r^5) r := by
    have hp := root_pos r
    convert! ((hasDerivAt_id' r).pow 3).div (((root_deriv r).pow 3).const_mul 3)
      (by dsimp; positivity) using 1
    norm_num
    field_simp
    ring_nf
    nlinarith only [congrArg (fun v => r^2*v) (root_sq r), root_sq r]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((show Continuous (fun r : ℝ => r^2/root r^5) from
      (by fun_prop : Continuous (fun r : ℝ => r^2)).div (root_cont.pow _) fun r =>
        pow_ne_zero _ (root_pos r).ne').intervalIntegrable ..)]
  simp [Q]

private theorem outer_int (r R : ℝ) : (∫ t in r..R, t/root t^5) =
    1/(3*root r^3) - 1/(3*root R^3) := by
  have hd (x : ℝ) : HasDerivAt (fun y => -1/(3*root y^3)) (x/root x^5) x := by
    have hp := root_pos x
    convert! (hasDerivAt_const x (-1:ℝ)).div (((root_deriv x).pow 3).const_mul 3)
      (by dsimp; positivity) using 1
    norm_num
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => t/root t^5) from
      continuous_id'.div (root_cont.pow 5) fun t => pow_ne_zero 5 (root_pos t).ne').intervalIntegrable ..)]
  ring

private theorem profile_cont (c : ℝ) (n : ℕ) : Continuous (fun r => c/root r^n) :=
  continuous_const.div (root_cont.pow n) fun r => pow_ne_zero _ (root_pos r).ne'

private theorem bubble_energy (b : ℝ) {R : ℝ} (hR : 0 < R) :
    coulombEnergy (radialBall R (fun r => b/root r^5)) = E b R := by
  rw [coulombEnergy,radial_energy hR (profile_cont _ _)]
  have i (r : ℝ) : (∫ t in (0:ℝ)..r, t^2 * (b/root t^5)) = b * Q r := by
    simp_rw [show ∀ t, t^2 * (b/root t^5) = b*(t^2/root t^5) by intro; ring,
      intervalIntegral.integral_const_mul,inner_int]
  have j (r : ℝ) : (∫ t in r..R, t * (b/root t^5)) = b * (1/(3*root r^3)-1/(3*root R^3)) := by
    simp_rw [show ∀ t, t * (b/root t^5) = b*(t/root t^5) by intro; ring,
      intervalIntegral.integral_const_mul,outer_int]
  have e (r : ℝ) :
      r*(b/root r^5)*(b * Q r + r*(b * (1/(3*root r^3)-1/(3*root R^3)))) =
        b^2/3 * (r^2/root r^6 - (r^2/root r^5)/root R^3) := by
    have hr := root_pos r
    have hR' := root_pos R
    have hq : b * Q r + r*(b * (1/(3*root r^3)-1/(3*root R^3))) =
        b*r/3*(1/root r-1/root R^3) := by
      unfold Q
      calc
        _ = b*r/3*((1+r^2)/root r^3-1/root R^3) := by ring
        _ = _ := by rw [← root_sq]; field_simp
    rw [hq]
    ring
  simp_rw [i,j,e]
  have hc (n : ℕ) : Continuous (fun r : ℝ => r^2/root r^n) :=
    (by fun_prop : Continuous (fun r : ℝ => r^2)).div (root_cont.pow _) fun r =>
      pow_ne_zero _ (root_pos r).ne'
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((hc 6).intervalIntegrable ..) (((hc 5).div_const (root R^3)).intervalIntegrable ..),
    intervalIntegral.integral_div,norm_int,inner_int]
  unfold E bubbleNorm
  ring

private theorem uniform_mass (k : ℝ) {S : ℝ} (hS : 0 < S) :
    (∫ x, radialBall S (fun _ => k) x) = V₀*S^3*k := by
  rw [radialBall_integral _ hS,intervalIntegral.integral_mul_const,integral_pow]
  norm_num [V₀]
  ring

private theorem uniform_energy (k : ℝ) {S : ℝ} (hS : 0 < S) :
    coulombEnergy (radialBall S (fun _ => k)) = 3*(V₀*S^3*k)^2/(5*S) := by
  rw [coulombEnergy,radial_energy hS continuous_const]
  have e (r : ℝ) : r*k*((∫ t in (0:ℝ)..r, t^2*k) + r * ∫ t in r..S, t*k) =
      k^2 * (S^2/2*r^2 - 1/6*r^4) := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,integral_pow,integral_id]
    norm_num
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun r : ℝ => S^2/2*r^2)).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun r : ℝ => 1/6*r^4)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  norm_num [V₀]
  field_simp
  ring

private def halo (R S k : ℝ) (x : Space) :=
  radialBall S (fun _ => k) (x-axis (R+3*S))
private def adj (b R S L : ℝ) := -massQ b R/(V₀*L*S^2)
private def bubble (b R : ℝ) := radialBall R (fun r => b^3/root r^6)
private def coreF (R : ℝ) := radialBall R (fun r => 1/root r^3)
private def coreG (b R : ℝ) := radialBall R (fun r => b/root r^5)

/-- Core amplitude b³ and halo amplitude (L/S)³. The halo centre is at
distance R+3S. Its mass is V₀ L³ independently of the radius S. -/
def bubbleDensity (b R S L : ℝ) (x : Space) :=
  bubble b R x + halo R S ((L/S)^3) x
/-- The core trial is left unnormalized. The same factor therefore occurs
in both parts of its Rayleigh quotient. -/
def bubbleTrial (b R S L : ℝ) (x : Space) :=
  coreF R x + halo R S (adj b R S L) x
private def bubbleG (b R S L : ℝ) (x : Space) :=
  coreG b R x + halo R S (L/S * adj b R S L) x

private theorem halo_local (R S k : ℝ) : Localized (halo R S k) :=
  (local_ball (continuous_const (y := k)) S).shift (axis (R+3*S))
private theorem halo_mass_eq (R k : ℝ) {S : ℝ} (hS : 0 < S) :
    (∫ x, halo R S k x) = V₀*S^3*k := by
  unfold halo
  rw [integral_sub_right_eq_self,uniform_mass _ hS]

private theorem disjoint {R S : ℝ} (hR : 0 < R) (hS : 0 < S) {x : Space}
    (hx : x ∈ Metric.ball (0:Space) R) : x-axis (R+3*S) ∉ Metric.ball (0:Space) S := by
  simp only [Metric.mem_ball,dist_zero_right] at hx ⊢
  have e := axis_norm (d := R+3*S) (by positivity)
  rw [norm_sub_rev]
  linarith [norm_sub_norm_le (axis (R+3*S)) x]

private theorem charge_eq {b R S L : ℝ} (hb : 0 < b) (hR : 0 < R) (hS : 0 < S) (hL : 0 < L) :
    charge (bubbleDensity b R S L) (bubbleTrial b R S L) = bubbleG b R S L := by
  have cube (t : ℝ) (ht : 0 ≤ t) : (t^3)^(1/3:ℝ) = t := by
    simpa [one_div] using Real.pow_rpow_inv_natCast ht (by decide : 3 ≠ 0)
  funext x
  by_cases hx : x ∈ Metric.ball (0:Space) R
  · simp only [charge,a,bubbleDensity,bubbleTrial,bubbleG,bubble,coreF,coreG,halo,radialBall,
      Set.indicator_of_mem hx,Set.indicator_of_notMem (disjoint hR hS hx), add_zero]
    rw [show b^3/root ‖x‖^6 = (b/root ‖x‖^2)^3 by rw [div_pow]; ring,
      cube _ (by positivity)]
    ring
  · by_cases hy : x-axis (R+3*S) ∈ Metric.ball (0:Space) S
    · simp only [charge,a,bubbleDensity,bubbleTrial,bubbleG,bubble,coreF,coreG,halo,radialBall,
        Set.indicator_of_notMem hx, Set.indicator_of_mem hy, zero_add, cube _ (div_pos hL hS).le]
    · simp [charge,bubbleTrial,bubbleG,coreF,coreG,halo,radialBall,hx,hy]

private theorem local_bubble (b R S L : ℝ) : Localized (bubbleDensity b R S L) :=
  (local_ball (profile_cont (b^3) 6) R).add (halo_local R S ((L/S)^3))

private theorem local_charge (b R S L : ℝ) : Localized (bubbleG b R S L) :=
  (local_ball (profile_cont b 5) R).add (halo_local R S (L/S * adj b R S L))

theorem bubble_mass (b L : ℝ) {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    (∫ x, bubbleDensity b R S L x) = b^3*bubbleNorm R + V₀*L^3 := by
  unfold bubbleDensity bubble
  rw [integral_add (radialBall_integrable (profile_cont _ _) _) (halo_local ..).int,
    radialBall_integral _ hR,halo_mass_eq _ _ hS]
  simp_rw [show ∀ t, t^2*(b^3/root t^6) = b^3*(t^2/root t^6) by intro; ring,
    intervalIntegral.integral_const_mul,norm_int]
  unfold bubbleNorm
  field_simp

private theorem core_charge_mass (b : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ x, coreG b R x) = massQ b R := by
  rw [coreG,radialBall_integral _ hR]
  simp_rw [show ∀ t, t^2*(b/root t^5) = b*(t^2/root t^5) by intro; ring,
    intervalIntegral.integral_const_mul,inner_int]
  unfold massQ
  ring

private theorem bubble_orthogonal {b R S L : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hS : 0 < S) (hL : 0 < L) :
    (∫ x, charge (bubbleDensity b R S L) (bubbleTrial b R S L) x) = 0 := by
  have hv := Vpos
  rw [charge_eq hb hR hS hL]
  unfold bubbleG
  erw [integral_add (local_ball (profile_cont b 5) R).int (halo_local ..).int,
    core_charge_mass _ hR,halo_mass_eq _ _ hS]
  unfold adj
  field_simp
  ring

private def denom (b R S L : ℝ) := bubbleNorm R + massQ b R^2/(V₀*L^2*S)
private def numerator (b R S : ℝ) :=
  E b R + 3*massQ b R^2/(5*S) - massQ b R^2/(R+3*S)

private theorem trial_square {b R S L : ℝ} (hR : 0 < R) (hS : 0 < S) (hL : 0 < L) :
    Integrable (fun x => bubbleTrial b R S L x ^ 2) ∧
    (∫ x, bubbleTrial b R S L x ^ 2) = denom b R S L := by
  have e : (fun x => bubbleTrial b R S L x ^ 2) =
      fun x => radialBall R (fun r => 1/root r^6) x + halo R S ((adj b R S L)^2) x := by
    funext x
    by_cases hx : x ∈ Metric.ball (0:Space) R
    · simp [bubbleTrial,coreF,halo,radialBall,hx,disjoint hR hS hx,← pow_mul]
    · by_cases hy : x-axis (R+3*S) ∈ Metric.ball (0:Space) S <;>
        simp [bubbleTrial,coreF,halo,radialBall,hx,hy]
  rw [e]
  have h₁ := radialBall_integrable (profile_cont 1 6) R
  have h₂ := (halo_local R S ((adj b R S L)^2)).int
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,radialBall_integral _ hR,halo_mass_eq _ _ hS]
  simp_rw [show ∀ r : ℝ, r^2 * (1/root r^6) = r^2/root r^6 by intro; ring, norm_int]
  unfold denom bubbleNorm adj
  have hv := Vpos
  field_simp

private theorem trial_energy {b R S L : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hS : 0 < S) (hL : 0 < L) :
    coulombEnergy (charge (bubbleDensity b R S L) (bubbleTrial b R S L)) =
      numerator b R S := by
  let k := L/S * adj b R S L
  let z := axis (R+3*S)
  have hz : ‖z‖ = R+3*S := axis_norm (by positivity)
  have hm : V₀*S^3*k = -massQ b R := by
    have := Vpos
    unfold k adj
    field_simp
  have hc : coulombPair (coreG b R) (halo R S k) = massQ b R * (-massQ b R)/(2*(R+3*S)) := by
    have he := separated_pair hR hS z (by linarith) (profile_cont b 5) (continuous_const (y := k))
    rw [uniform_mass k hS,hm,hz] at he
    exact he.trans (by rw [show (∫ x, radialBall R (fun r => b/root r^5) x) = massQ b R
      from core_charge_mass b hR])
  have hh : coulombEnergy (halo R S k) = 3*(-massQ b R)^2/(5*S) := by
    unfold halo
    rw [energy_shift,uniform_energy _ hS,hm]
  rw [charge_eq hb hR hS hL]
  change coulombEnergy (fun x => coreG b R x + halo R S k x) = _
  rw [energy_add (show Localized (coreG b R) from local_ball (profile_cont b 5) _)
    (halo_local ..),hc,hh,coreG,bubble_energy b hR,numerator]
  rw [div_mul_eq_div_div (massQ b R * (-massQ b R)) 2 (R+3*S)]
  ring

/-- For each fixed truncation the ratio between signed charge and density
is bounded. Finite price cost therefore suffices even for unbounded prices. -/
private theorem price_domain {b R S L : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hS : 0 < S) (hL : 0 < L) {μ : Space → ℝ}
    (hi : Integrable (fun x => μ x * bubbleDensity b R S L x)) :
    Integrable (fun x => μ x * bubbleG b R S L x) := by
  classical
  let K := adj b R S L / (L/S)^2
  let r := (Metric.ball (0:Space) R).piecewise (fun x => root ‖x‖/b^2) (fun _ => K)
  have hm : Measurable r := Measurable.piecewise Metric.isOpen_ball.measurableSet
    ((root_cont.comp continuous_norm).div_const _).measurable measurable_const
  have hr (x : Space) : ‖r x‖ ≤ max (root R/b^2) |K| := by
    by_cases hx : x ∈ Metric.ball (0:Space) R
    · rw [show r x = root ‖x‖/b^2 from Set.piecewise_eq_of_mem _ _ _ hx,
        Real.norm_of_nonneg (div_nonneg (root_pos _).le (sq_nonneg b))]
      simp only [Metric.mem_ball,dist_zero_right] at hx
      apply le_trans _ (le_max_left ..)
      unfold root
      gcongr
    · simp [r,hx]
  refine (hi.bdd_mul hm.aestronglyMeasurable (.of_forall hr)).congr
    (.of_forall fun x => ?_)
  have he : r x * bubbleDensity b R S L x = bubbleG b R S L x := by
    by_cases hx : x ∈ Metric.ball (0:Space) R
    · simp only [r,Set.piecewise_eq_of_mem _ _ _ hx,bubbleDensity,bubbleG,bubble,coreG,halo,radialBall,
        Set.indicator_of_mem hx,Set.indicator_of_notMem (disjoint hR hS hx),add_zero]
      have := root_pos ‖x‖
      field_simp
    · by_cases hy : x-axis (R+3*S) ∈ Metric.ball (0:Space) S
      · simp [r,K,bubbleDensity,bubbleG,bubble,coreG,halo,radialBall,hx,hy]
        field_simp
      · simp [bubbleDensity,bubbleG,bubble,coreG,halo,radialBall,hx,hy]
  dsimp only
  rw [mul_left_comm,he]

private theorem witness_for_parameters {b R S L M : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hS : 0 < S) (hL : 0 < L) (hM : 0 < M) (he : b^3*bubbleNorm R + V₀*L^3 = M)
    (hn : 0 < bubbleNorm R) :
    Density M (bubbleDensity b R S L) ∧ (prices (bubbleDensity b R S L)).Nonempty ∧
    ∀ F μ c, AdmissibleFormPrice (bubbleDensity b R S L) F μ c →
      numerator b R S / denom b R S L ≤ formCost (bubbleDensity b R S L) F μ c := by
  have hu : ∀ x, 0 ≤ bubbleDensity b R S L x := by
    intro x
    unfold bubbleDensity bubble halo radialBall
    apply add_nonneg
    · apply Set.indicator_nonneg
      intro y _
      have := root_pos ‖y‖
      positivity
    · apply Set.indicator_nonneg
      intro _ _
      positivity
  have hd := local_density hM (local_bubble b R S L) hu ((bubble_mass b L hR hS).trans he)
  refine ⟨hd,local_prices hd (local_bubble ..),?_⟩
  intro F μ c hp
  have hg := local_charge b R S L
  obtain ⟨hi,hs⟩ := trial_square (b := b) hR hS hL
  have hf : AdmissibleTrial (bubbleDensity b R S L) μ (bubbleTrial b R S L) := by
    refine ⟨((local_ball (profile_cont 1 3) R).add (halo_local R S (adj b R S L))).int.aestronglyMeasurable,
      hi,?_,?_,?_,?_⟩
    · rw [charge_eq hb hR hS hL]; exact hg.int
    · rw [charge_eq hb hR hS hL]; exact price_domain hb hR hS hL hp.price_int
    · rw [charge_eq hb hR hS hL]; exact pair_int hg hg
    · rw [hs,denom]
      have := Vpos
      positivity
  have ht := projected_trial_le_cost hp hf (bubble_orthogonal hb hR hS hL)
  erw [trial_energy hb hR hS hL,hs] at ht
  exact ht

private theorem norm_limit : Tendsto bubbleNorm atTop (𝓝 (Real.pi^2/4)) := by
  let F (t : ℝ) := t*(t^2-1)/(8*(1+t^2)^2)
  have hc : ContinuousAt F 0 := by unfold F; fun_prop (disch := norm_num)
  have hf : Tendsto (fun r : ℝ => r*(1-r^2)/(8*(1+r^2)^2)) atTop (𝓝 0) := by
    have h := hc.tendsto.comp (tendsto_id.inv_tendsto_atTop : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))
    rw [show F 0 = 0 by norm_num [F]] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    dsimp [F]
    field_simp
    ring
  have ht : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hh := ((ht.div_const 8).sub hf).const_mul (4*Real.pi)
  rw [show 4*Real.pi*(Real.pi/2/8-0) = Real.pi^2/4 by ring] at hh
  exact hh

private theorem core_limit (b : ℝ) :
    Tendsto (fun R => E b R/bubbleNorm R) atTop (𝓝 (2*Real.pi*b^2/3)) := by
  let F (t : ℝ) := 4*Real.pi*t^3/(3*(1+t^2)^3)
  have hc : ContinuousAt F 0 := by unfold F; fun_prop (disch := norm_num)
  have hq : Tendsto (fun R => 4*Real.pi*Q R/root R^3) atTop (𝓝 0) := by
    have h := hc.tendsto.comp (tendsto_id.inv_tendsto_atTop : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))
    rw [show F 0 = 0 by norm_num [F]] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    dsimp [F,Q]
    have he : root R^6 = (1+R^2)^3 := by rw [← root_sq]; ring
    calc
      _ = 4*Real.pi*R^3/(3*(1+R^2)^3) := by field_simp; ring
      _ = _ := by rw [← he]; ring
  unfold E
  have h := ((norm_limit.sub hq).const_mul (2*Real.pi*b^2/3)).div norm_limit (by positivity)
  simpa only [sub_zero,mul_div_cancel_right₀ _ (by positivity : Real.pi^2/4 ≠ 0)] using! h

private theorem halo_limit (b R L : ℝ) (hn : 0 < bubbleNorm R) (hl : 0 < L) :
    Tendsto (fun S => numerator b R S / denom b R S L) atTop (𝓝 (E b R/bubbleNorm R)) := by
  have hv := Vpos
  have h₁ : Tendsto (fun S : ℝ => 3*massQ b R^2/(5*S)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have h₂ : Tendsto (fun S : ℝ => massQ b R^2/(R+3*S)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop
      (tendsto_id.const_mul_atTop (by norm_num)))
  have h₃ : Tendsto (fun S : ℝ => massQ b R^2/(V₀*L^2*S)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
  have h := (((tendsto_const_nhds (x := E b R)).add h₁).sub h₂).div
    ((tendsto_const_nhds (x := bubbleNorm R)).add h₃) (by positivity)
  simpa only [add_zero,sub_zero,numerator,denom] using! h

private theorem amplitude {M : ℝ} (hM : 0 < M) :
    ∃ b : ℝ, 0 < b ∧ b^3*(Real.pi^2/4) = M ∧ 2*Real.pi*b^2/3 = sharpConst M := by
  let b := (M/(Real.pi^2/4))^(1/3:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hc : b^3 = M/(Real.pi^2/4) := by
    simpa [b,one_div] using Real.rpow_inv_natCast_pow (x := M/(Real.pi^2/4))
      (by positivity) (by decide : 3 ≠ 0)
  refine ⟨b,hb,by rw [hc]; field_simp,?_⟩
  have e : (2*Real.pi*b^2/3)^3 = (sharpConst M)^3 := by
    unfold sharpConst
    rw [mul_pow (2/3:ℝ), ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4*M/Real.sqrt Real.pi)]
    norm_num [Real.rpow_two,div_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le]
    have hx : b^6 = (M/(Real.pi^2/4))^2 := by rw [← hc]; ring
    ring_nf
    rw [hx]
    field_simp
    ring
  exact (Odd.pow_injective (show Odd 3 from ⟨1,rfl⟩)) e

/- Choose a slightly subcritical amplitude, then a truncation radius.
For each fixed truncation the remaining mass defines L, and the S limit
removes the extra norm, the cross energy and the halo self energy. -/
private theorem parameters {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ b R S L : ℝ, 0 < b ∧ 0 < R ∧ 0 < S ∧ 0 < L ∧ 0 < bubbleNorm R ∧
      b^3*bubbleNorm R + V₀*L^3 = M ∧ sharpConst M-ε < numerator b R S / denom b R S L := by
  obtain ⟨b₀,hb₀,hm,he⟩ := amplitude hM
  have hlim : Tendsto (fun b : ℝ => 2*Real.pi*b^2/3) (𝓝[<] b₀) (𝓝 (sharpConst M)) := by
    rw [← he]
    exact (by fun_prop : Continuous (fun b : ℝ => 2*Real.pi*b^2/3)).continuousWithinAt
  obtain ⟨b,hb,hl,hb'⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hb₀)).and
      (hlim.eventually (lt_mem_nhds (show sharpConst M-ε < sharpConst M by linarith))))).exists
  have hb0 : 0 < b := hl
  have hb1 : b < b₀ := hb
  have hb2 : sharpConst M-ε < 2*Real.pi*b^2/3 := hb'
  have hm' : b^3 * (Real.pi^2/4) < M := by
    rw [← hm]
    gcongr
  have hp : 0 < Real.pi^2/4 := by positivity
  have hnt := norm_limit.eventually (lt_mem_nhds hp)
  have hmass := (norm_limit.const_mul (b^3)).eventually (gt_mem_nhds hm')
  obtain ⟨R,hR,hn,hr,hq⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hnt.and (hmass.and ((core_limit b).eventually (lt_mem_nhds hb2))))).exists
  have hn' : 0 < bubbleNorm R := hn
  have hd : 0 < M-b^3*bubbleNorm R := sub_pos.mpr hr
  have hq' : sharpConst M-ε < E b R/bubbleNorm R := hq
  have hv := Vpos
  let L := ((M-b^3*bubbleNorm R)/V₀)^(1/3:ℝ)
  have hL : 0 < L := by unfold L; positivity
  have hl3 : L^3 = (M-b^3*bubbleNorm R)/V₀ := by
    simpa [L,one_div] using Real.rpow_inv_natCast_pow (x := (M-b^3*bubbleNorm R)/V₀)
      (by positivity) (by decide : 3 ≠ 0)
  obtain ⟨S,hS,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((halo_limit b R L hn' hL).eventually (lt_mem_nhds hq'))).exists
  exact ⟨b,R,S,L,hb0,hR,hS,hL,hn',by rw [hl3]; field_simp; ring,hs⟩

theorem eps_witness {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Space → ℝ, (0 ≤ ρ ∧ (∫ x, ρ x) = M) ∧
      ∀ F μ c, AdmissibleFormPrice ρ F μ c →
        2/3*(4*M/Real.sqrt Real.pi)^(2/3:ℝ)-ε < formCost ρ F μ c := by
  obtain ⟨b,R,S,L,hb,hR,hS,hL,hn,he,ht⟩ := parameters hM hε
  obtain ⟨hd,_,hu⟩ := witness_for_parameters hb hR hS hL hM he hn
  exact ⟨_,⟨hd.nn,hd.mass⟩,fun F μ c h => ht.trans_le (hu F μ c h)⟩

theorem eps_witness_mem {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ zeroResidualCosts M, sharpConst M-ε < v := by
  obtain ⟨b,R,S,L,hb,hR,hS,hL,hn,he,ht⟩ := parameters hM hε
  obtain ⟨hd,hne,hu⟩ := witness_for_parameters hb hR hS hL hM he hn
  refine ⟨_,⟨_,hd,hne,rfl⟩,ht.trans_le (le_csInf hne ?_)⟩
  rintro v ⟨F,μ,c,hp,rfl⟩
  exact hu F μ c hp

theorem zeroResidualCosts_nonempty {M : ℝ} (hM : 0 < M) :
    (zeroResidualCosts M).Nonempty := by
  obtain ⟨v,hv,_⟩ := eps_witness_mem hM one_pos
  exact ⟨v,hv⟩

theorem bubble_halo_lower {M : ℝ} (hM : 0 < M) (hb : BddAbove (zeroResidualCosts M)) :
    2/3*(4*M/Real.sqrt Real.pi)^(2/3:ℝ) ≤ sSup (zeroResidualCosts M) := by
  change sharpConst M ≤ _
  by_contra! h
  obtain ⟨v,hv,ht⟩ := eps_witness_mem hM (sub_pos.mpr h)
  linarith only [ht,le_csSup hb hv]

theorem cube_ratio_obstruction : (4096 / 2187 : ℝ) > (1174 / 1000) ^ 3 := by norm_num

/-- **Strict `M = 1` cube-ratio obstruction.**  The sharp zero-residual constant at unit mass
strictly exceeds the Perdew–Sun threshold: `C_PS < sharpConst 1`.  Equivalent to the rational
`4096/2187 > (1174/1000)³` after the `π` in both cubes cancels. -/
theorem sharp_gt_cPS : 1174 / 1000 * diracConstant < sharpConst 1 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hb : (0 : ℝ) ≤ sharpConst 1 := by unfold sharpConst; positivity
  apply lt_of_pow_lt_pow_left₀ 3 hb
  have hs3 : (sharpConst 1) ^ 3 = 128 / (27 * Real.pi) := by
    unfold sharpConst
    rw [mul_pow, ← Real.rpow_natCast ((4 * 1 / Real.sqrt Real.pi) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity),
        show (2 / 3 : ℝ) * (3 : ℕ) = 2 by push_cast; ring, Real.rpow_two, div_pow, div_pow, hsqrt]
    ring
  have hc3 : (1174 / 1000 * diracConstant) ^ 3 = (1174 / 1000) ^ 3 * (81 / 32) / Real.pi := by
    have hc : ((6 / Real.pi) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 6 / Real.pi := by
      simpa [one_div] using Real.rpow_inv_natCast_pow (x := 6 / Real.pi)
        (by positivity) (by decide : 3 ≠ 0)
    unfold diracConstant
    rw [mul_pow, mul_pow, hc]; ring
  rw [hs3, hc3, ← div_div]
  gcongr
  nlinarith [cube_ratio_obstruction]

end PerdewSunSchurPSD.ConstantContact
