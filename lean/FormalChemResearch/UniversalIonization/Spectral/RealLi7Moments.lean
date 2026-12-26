module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Rotation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open HeSpatial
namespace LiCore

variable {u : H1} {φ : Wave} {Δ : ℝ}

def gap := -(45/8:ℝ) - E 3 2
theorem gap_pos : 0 < gap := sub_pos.mpr below

def Floor (φ : Wave) (Δ : ℝ) := ∀ v : H1,
  (∫ x, star (amp φ x) * val v x) = 0 → Δ * ‖val v‖^2 ≤ energy3 v - E 3 2 * ‖val v‖^2

theorem floor_of_core (h : CoreBound 3 u φ) : Floor φ gap := by
  intro v hv
  have e := (of_core h).floor v ((rep_inner h.2.2.2 v).trans hv)
  unfold gap
  linarith only [e]

theorem State.mass (h : State u) : (∫ x, ρ u x) = 1 := (l2_norm_sq (val u)).symm.trans h.1
section
attribute [local irreducible] E lift fermionGraph fermionGraphValue graphFormVector
  coulombFormOperator formEnergy
set_option maxHeartbeats 1000000 in
theorem State.projected (h : State u) (hr : Represents u φ) (gap : Floor φ Δ) (v : H1) :
    Δ * (‖val v‖ ^ 2 - ‖⟪val u, val v⟫_ℂ‖ ^ 2) ≤ energy3 v - E 3 2 * ‖val v‖ ^ 2 := by
  let z := ⟪val u, val v⟫_ℂ
  let r := v - z • u
  have e : z • u + r = v := by unfold r; abel
  have ho : ⟪val u, val r⟫_ℂ = 0 := by
    change ⟪val u, val v - z • val u⟫_ℂ = _
    rw [inner_sub_right, inner_smul_right, he_inner_one h.1, mul_one]
    exact sub_self _
  have hf := gap r ((rep_inner hr r).symm.trans ho)
  obtain ⟨hm,hq⟩ := li_weak_split ((lift_mass _).trans h.1) h.2
    ((lift_inner u r).trans ho) z
  have hl : z • lift u + lift r = lift v := by
    simpa only [map_add, map_smul] using congrArg lift e
  rw [hl,lift_mass,lift_mass] at hm
  rw [hl,lift_energy,lift_energy] at hq
  change Δ * (‖val v‖ ^ 2 - ‖z‖ ^ 2) ≤ _
  rw [hm,hq]
  linarith only [hf]

end

private theorem pot_cancel (p : M) (u : H1) (w : X → ℝ) :
    pot w (p.apply u) (p.apply u) = pot w (p.apply (p.apply u)) u := by
  apply integral_congr_ae
  filter_upwards [p.apply_value (p.apply u),p.apply_value u] with x hx hy
  simp only [val, hx,hy, RCLike.inner_apply, div_eq_mul_inv, map_mul,Complex.conj_ofReal]
  ring

theorem State.ims (h : State u) (p : M) :
    energy3 (p.apply u) - E 3 2 * ‖val (p.apply u)‖ ^ 2 = 1/2 * dirichlet u p.value := by
  have hw := congrArg Complex.re (h.weak_right (p.apply (p.apply u)))
  rw [Complex.re_ofReal_mul, l2_multiplier_pairing p.value (val u) (val (p.apply u))
    (val (p.apply (p.apply u))) (p.apply_value u) (p.apply_value _)] at hw
  have hd (i a) : ‖grad (p.apply u) i a‖ ^ 2 -
      (⟪grad (p.apply (p.apply u)) i a,grad u i a⟫_ℂ).re =
      mean u (fun x => dx p.value i a x ^ 2) := by
    apply l2_ims_identity p.value (dx p.value i a) (grad u i a) (val u)
    · exact p.apply_gradient u (i,a)
    filter_upwards [p.apply_gradient (p.apply u) (i,a), p.apply_value u] with x hx hy
    rw [hx,hy]
    rfl
  have hc : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  have ht : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  have hj (v : L) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [← hw]
  simp only [energy3,form3, pot_cancel,Complex.add_re,Complex.sub_re,
    show ∀ z : ℂ, (1/2 * z).re = 1/2 * z.re from fun z => by rw [hc,Complex.re_ofReal_mul],
    show ∀ z : ℂ, (3 * z).re = 3 * z.re from fun z => by rw [ht,Complex.re_ofReal_mul],
    Complex.re_sum,hj,dirichlet,← hd,Finset.sum_sub_distrib]
  ring

theorem State.poincare (h : State u) (hr : Represents u φ) (gap : Floor φ Δ) (p : M) :
    Δ * (mean u (fun x => p.value x ^ 2) - mean u p.value ^ 2) ≤
      1/2 * dirichlet u p.value := by
  have e := h.projected hr gap (p.apply u)
  rw [h.ims, multiplier_sq, multiplier_inner, Complex.norm_real, Real.norm_eq_abs, sq_abs] at e
  exact e


variable {f g : X → ℝ}

private theorem trunc_dx (hf : ContDiff ℝ ∞ f) (k : ℕ) (i a) (x : X) :
    dx (trunc hf k).value i a x = dx (χ k) i a x * f x + χ k x * dx f i a x :=
  smooth_lineDeriv_mul (truncationMultiplier 2 k).regular hf x _

private theorem trunc_bound (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, 0 ≤ g x) (h0 : ∀ x, |f x| ≤ 2 * ‖x‖ * g x)
    (h1 : ∀ i a x, |dx f i a x| ≤ 2 * g x) (k : ℕ) (i a) (x : X) :
    |dx (trunc hf k).value i a x| ≤ (4 * (Real.pi * smoothTransitionBound) + 2) * g x := by
  have hr := truncationRadius_pos k
  have hb := mul_pos Real.pi_pos smoothTransitionBound_pos
  rw [trunc_dx,add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_mul]
    by_cases h : ∀ j, ‖x j‖ ≤ 2 * truncationRadius k
    · have hx := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * truncationRadius k)).mpr h
      apply (mul_le_mul (truncation_derivative_scaled k x i a)
        ((h0 x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
          (by norm_num : (0:ℝ) ≤ 2)) (hg x))) (abs_nonneg _) (by positivity)).trans
      exact le_of_eq (by field_simp; ring)
    push Not at h
    obtain ⟨j,hj⟩ := h
    rw [dx,truncation_gradient_zero k x j i a hj, abs_zero, zero_mul]
    exact mul_nonneg (by positivity) (hg x)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (truncation_value_le_one k x)).trans (h1 i a x)

private theorem dirichlet_limit (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, 0 ≤ g x) (h0 : ∀ x, |f x| ≤ 2 * ‖x‖ * g x)
    (h1 : ∀ i a x, |dx f i a x| ≤ 2 * g x)
    (hi : Integrable (fun x => g x ^ 2 * ρ u x)) :
    Tendsto (fun k => dirichlet u (trunc hf k).value) atTop (𝓝 (dirichlet u f)) := by
  unfold dirichlet mean
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => ?_
  let C := 4 * (Real.pi * smoothTransitionBound) + 2
  apply tendsto_integral_of_dominated_convergence (fun x => C ^ 2 * (g x ^ 2 * ρ u x))
  · intro k
    exact (((trunc hf k).derivative_continuous (i,a)).pow 2).aestronglyMeasurable.mul
      (int_ρ u).aestronglyMeasurable
  · exact hi.const_mul _
  · intro k
    refine Eventually.of_forall fun x => ?_
    have ht := pow_le_pow_left₀ (abs_nonneg _) (trunc_bound hf hg h0 h1 k i a x) 2
    rw [sq_abs, mul_pow] at ht
    have hρ : 0 ≤ ρ u x := sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg (dx (trunc hf k).value i a x)) hρ),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [truncation_eventually_identity x] with k hk
  have e : dx (χ k) i a x = 0 := hk.2 i a
  rw [trunc_dx,e,show χ k x = 1 from hk.1,zero_mul,zero_add,one_mul]

theorem State.trunc_mean_odd (h : State u) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ x, f (-x) = -f x) :
    Tendsto (fun k => mean u (trunc hf k).value) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  symm
  apply neg_eq_self.mp
  unfold mean
  rw [← integral_neg]
  refine Eq.trans ?_ (neg_integral _)
  apply integral_congr_ae
  filter_upwards [h.even] with x hx
  change -(χ k x * f x * ρ u x) = χ k (-x) * f (-x) * ρ u (-x)
  rw [even_χ, ho, ρ, ρ, hx,mul_neg,neg_mul]

/-- Exhaustion by the regions on which the smooth multiplier agrees with the polynomial. -/
theorem State.moment (h : State u) (hr : Represents u φ) (gap : Floor φ Δ)
    (hΔ : 0 < Δ) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, 0 ≤ g x) (h0 : ∀ x, |f x| ≤ 2 * ‖x‖ * g x)
    (h1 : ∀ i a x, |dx f i a x| ≤ 2 * g x)
    (hi : Integrable (fun x => g x ^ 2 * ρ u x))
    {m : ℝ} (hm : Tendsto (fun k => mean u (trunc hf k).value) atTop (𝓝 m)) :
    Integrable (fun x => f x ^ 2 * ρ u x) ∧
    mean u (fun x => f x ^ 2) ≤ 1/2 * dirichlet u f / Δ + m ^ 2 := by
  let A (k : ℕ) := {x : X | χ k x = 1}
  have ha : AECover volume atTop A :=
    ⟨Eventually.of_forall fun x => (truncation_eventually_identity x).mono fun _ hk => hk.1,
     fun k => measurableSet_eq_fun (truncationMultiplier 2 k).regular.continuous.measurable
       measurable_const⟩
  let w := fun x => f x ^ 2 * ρ u x
  let B (k : ℕ) := 1/2 * dirichlet u (trunc hf k).value / Δ + mean u (trunc hf k).value ^ 2
  have ht : Tendsto B atTop (𝓝 (1/2 * dirichlet u f / Δ + m ^ 2)) :=
    (((dirichlet_limit hf hg h0 h1 hi).const_mul _).div_const _).add (hm.pow 2)
  have localBound (k) : IntegrableOn w (A k) ∧ (∫ x in A k, w x) ≤ B k := by
    let p := trunc hf k
    let b := fun x => p.value x ^ 2 * ρ u x
    have hb : Integrable b := by
      apply (int_ρ (p.apply u)).congr
      filter_upwards [p.apply_value u] with x hx
      simp only [ρ,val,hx,scaled_norm_sq,b]
    have e : Set.EqOn w b (A k) := by
      intro x hx
      change _ = (χ k x * f x) ^ 2 * ρ u x
      rw [show χ k x = 1 from hx,one_mul]
    rw [integrableOn_congr_fun e (ha.measurableSet k),setIntegral_congr_fun (ha.measurableSet k) e]
    refine ⟨hb.integrableOn, (setIntegral_le_integral hb
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_⟩
    unfold B
    apply (sub_le_iff_le_add).mp
    rw [le_div_iff₀ hΔ,mul_comm]
    exact h.poincare hr gap p
  obtain ⟨C,hC⟩ := ht.isBoundedUnder_le
  have hC' : ∀ᶠ k in atTop, B k ≤ C := hC
  have hw := ha.integrable_of_integral_bounded_of_nonneg_ae (f := w) C
    (fun k => (localBound k).1) (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hC'.mono fun k hk => (localBound k).2.trans hk)
  exact ⟨hw,le_of_tendsto_of_tendsto (ha.integral_tendsto_of_countably_generated hw) ht
    (Eventually.of_forall fun k => (localBound k).2)⟩

theorem State.linear_bound (h : State u) (hr : Represents u φ) (gap : Floor φ Δ)
    (hΔ : 0 < Δ) (l : X →L[ℝ] ℝ) (hl : ∀ x, |l x| ≤ 2 * ‖x‖)
    (hd : ∀ i a, |l (direction i a)| ≤ 1) :
    Integrable (fun x => (l x)^2 * ρ u x) ∧
    mean u (fun x => (l x)^2) ≤ 1/2 * (∑ i, ∑ a, l (direction i a) ^ 2) / Δ := by
  have hi : Integrable (fun x => (1:ℝ)^2 * ρ u x) := by simpa using int_ρ u
  have hm := h.moment hr gap hΔ l.contDiff (g := fun _ => 1) (fun _ => zero_le_one)
    (fun x => by rw [mul_one]; exact hl x)
    (fun i a x => by rw [dx_linear]; linarith [hd i a]) hi
    (h.trunc_mean_odd l.contDiff (fun x => map_neg l x))
  simpa only [dirichlet,mean,dx_linear, integral_const_mul,h.mass,mul_one,
    zero_pow (by decide : 2 ≠ 0),add_zero] using hm

theorem State.coordinate (h : State u) (hr : Represents u φ) (gap : Floor φ Δ)
    (hΔ : 0 < Δ) (j : Fin 3) :
    Integrable (fun x : X => x 0 j ^ 2 * ρ u x) ∧
    mean u (fun x => x 0 j ^ 2) ≤ 1/2 / Δ := by
  have e (i a) : coord j (direction i a) =
      if i = 0 then (if a = j then 1 else 0) else 0 :=
    (dx_linear (coord j) i a 0).symm.trans (dx_coord j i a 0)
  have ht := h.linear_bound hr gap hΔ (coord j)
    (fun x => (coord_bound j x).trans (by linarith [norm_nonneg x]))
    (fun i a => by rw [e]; split_ifs <;> norm_num)
  have hs : (∑ i, ∑ a, coord j (direction i a) ^ 2) = 1 := by
    simp [e,ite_pow]
  rw [hs,mul_one] at ht
  exact ht

theorem State.radius (h : State u) (hr : Represents u φ) (gap : Floor φ Δ) (hΔ : 0 < Δ) :
    Integrable (fun x => rad x * ρ u x) ∧ mean u rad ≤ 3/2 / Δ := by
  have hi (j) := (h.coordinate hr gap hΔ j).1
  unfold mean
  simp only [rad_sum, Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => (h.coordinate hr gap hΔ j).2).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

private theorem mean_scale (u : H1) (f : X → ℝ) (b : ℝ) :
    mean u (fun x => b * f x) = b * mean u f := by
  simp only [mean,mul_assoc,integral_const_mul]

theorem State.radius_fourth (h : State u) (hr : Represents u φ)
    (gap : Floor φ Δ) (hΔ : 0 < Δ) :
    Integrable (fun x => rad x ^ 2 * ρ u x) ∧
    mean u (fun x => rad x ^ 2) ≤ 2 * mean u rad / Δ + mean u rad ^ 2 := by
  have hf : ContDiff ℝ ∞ rad := (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin 2 => Space) 0)
  have hi := (h.radius hr gap hΔ).1
  have hd : dirichlet u rad = 4 * mean u rad := by
    have he (a : Fin 3) : mean u (fun x => dx rad 0 a x ^ 2) =
        4 * mean u (fun x => x 0 a ^ 2) := by
      rw [← mean_scale]
      congr 1
      funext x
      rw [dx_rad, ite_eq_left rfl]
      ring
    have hz (a : Fin 3) : mean u (fun x => dx rad 1 a x ^ 2) = 0 := by
      simp [mean, dx_rad]
    rw [dirichlet,Fin.sum_univ_two]
    simp only [he,hz,Finset.sum_const_zero,add_zero,← Finset.mul_sum]
    congr 1
    unfold mean
    simp only [rad_sum,Finset.sum_mul]
    rw [integral_finsetSum _ (fun j _ => (h.coordinate hr gap hΔ j).1)]
  have hb := h.moment hr gap hΔ hf (g := fun x => ‖x 0‖) (fun _ => norm_nonneg _)
    (fun x => by
      rw [rad,abs_of_nonneg (sq_nonneg _),sq]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_le_pi_norm x 0,norm_nonneg x])
        (norm_nonneg _))
    (fun i a x => by
      rw [dx_rad]
      split
      · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x 0) a) (by norm_num)
      · rw [abs_zero]; positivity)
    hi (trunc_mean_limit hf hi)
  rwa [hd,← mul_assoc,show (1/2 : ℝ) * 4 = 2 by norm_num] at hb


theorem radius_integrable (h : CoreBound 3 u φ) :
    Integrable (fun p : P => ‖p.1‖ ^ 2 * ‖φ p.1 p.2‖ ^ 2) :=
  rep_integrable h.2.2.2 (fun p => ‖p.1‖ ^ 2)
    ((of_core h).radius h.2.2.2 (floor_of_core h) gap_pos).1

theorem fourth_integrable (h : CoreBound 3 u φ) :
    Integrable (fun p : P => ‖p.1‖ ^ 4 * ‖φ p.1 p.2‖ ^ 2) := by
  refine rep_integrable h.2.2.2 (fun p => ‖p.1‖ ^ 4) ?_
  simpa only [rad,← pow_mul] using
    ((of_core h).radius_fourth h.2.2.2 (floor_of_core h) gap_pos).1

theorem fourth_le (h : CoreBound 3 u φ) :
    heOneElectronR4 φ ≤ 2 * heOneElectronR2 φ / gap + heOneElectronR2 φ ^ 2 := by
  have e := ((of_core h).radius_fourth h.2.2.2 (floor_of_core h) gap_pos).2
  rw [rep_r2 h.2.2.2] at e
  rw [heOneElectronR4,← rep_mean h.2.2.2 (fun p => ‖p.1‖ ^ 4)]
  simpa only [rad,← pow_mul] using e

theorem close (h : CoreBound 3 u φ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • val u - val Li7.trialU‖ ≤ 2065/1000000 :=
  core_close h.1 (of_core h).2

theorem close_ae (h : CoreBound 3 u φ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      Real.sqrt (∫ p : P, ‖z * φ p.1 p.2 - Li7.trialPhi p.1 p.2‖^2) ≤ 2065/1000000 := by
  obtain ⟨z,hz,hd⟩ := close h
  refine ⟨z,hz,?_⟩
  rw [← (volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => ‖z * φ p.1 p.2 - Li7.trialPhi p.1 p.2‖^2)]
  have e := lp_norm_sq (z • val u - val Li7.trialU)
  rw [← Real.sqrt_sq (norm_nonneg _) ] at hd
  rw [e] at hd
  refine le_trans (le_of_eq (congrArg Real.sqrt (integral_congr_ae ?_))) hd
  filter_upwards [Lp.coeFn_sub (z • val u) (val Li7.trialU),Lp.coeFn_smul z (val u),
    h.2.2.2,Li7.trial_rep] with x hs hm hx hy
  simp only [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,hx,hy]
  rfl

theorem radius_compare (h : CoreBound 3 u φ) :
    heOneElectronR2 φ ≤ 44628/100000 +
      2065/1000000 * (Real.sqrt (heOneElectronR4 φ) + 73/100) := by
  obtain ⟨z,hz,hd⟩ := close_ae h
  have e (x : Space) : (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 := by ring
  have hc := moment_comparison ((rep_mem h.2.2.2).const_mul z) Li7.trial_mem
    (w := fun p => ‖p.1‖ ^ 2) (by fun_prop)
    (by simpa only [e,norm_mul,hz,one_mul] using fourth_integrable h)
    (by simpa only [e] using Li7.trial_r4_exact.1)
  simp only [e,norm_mul,hz,one_mul] at hc
  have ht : Real.sqrt (heOneElectronR4 Li7.trialPhi) ≤ 73/100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,Li7.li_trial_moments.2.1.trans (by norm_num)⟩
  exact hc.trans (add_le_add Li7.li_trial_moments.1
    (mul_le_mul hd (add_le_add le_rfl ht) (by positivity) (by norm_num)))

theorem bounds (h : CoreBound 3 u φ) : heOneElectronR2 φ ≤ 451/1000 ∧
    heOneElectronR4 φ ≤ 3/4 := by
  have g : 1654/1000 ≤ gap := by unfold gap; linarith only [li_core_temple.2.1]
  have hp : 0 ≤ heOneElectronR2 φ := integral_nonneg fun _ => by positivity
  have hb := (fourth_le h).trans (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) g) le_rfl)
  have hs : Real.sqrt (heOneElectronR4 φ) ≤ heOneElectronR2 φ + 61/100 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,hb.trans (by nlinarith)⟩
  have hn : heOneElectronR2 φ ≤ 451/1000 := by linarith only [radius_compare h,hs]
  exact ⟨hn,hb.trans (by nlinarith)⟩

/-- Project the reference vector orthogonally to the trial before applying Cauchy. -/
theorem overlap_transfer {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {x y v : V} {a b d : ℝ}
    (hx : ‖x‖^2 = 1) (hy : ‖y‖^2 = 1) (hv : ‖v‖^2 = 1)
    (hd : ‖x-y‖ ≤ d) (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : d^2 ≤ 2)
    (h₁ : a^2 ≤ ‖⟪v,y⟫_ℂ‖^2) (h₂ : 1 - ‖⟪v,y⟫_ℂ‖^2 ≤ b^2) :
    a * (1 - d^2/2) - b*d ≤ ‖⟪v,x⟫_ℂ‖ := by
  let w := v - ⟪y,v⟫_ℂ • y
  have hw : ‖w‖^2 = 1 - ‖⟪v,y⟫_ℂ‖^2 := by
    unfold w
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, mul_pow, hy, hv,
      ← inner_conj_symm (𝕜 := ℂ) y v, Complex.conj_mul', RCLike.norm_conj, ← Complex.ofReal_pow]
    change 1 - 2 * ‖⟪v,y⟫_ℂ‖^2 + ‖⟪v,y⟫_ℂ‖^2 * 1 = _
    ring
  have hi := (norm_inner_le_norm (𝕜 := ℂ) w (x-y)).trans
    (mul_le_mul (le_of_sq_le_sq (hw.trans_le h₂) hb) hd (norm_nonneg _) hb)
  have he : ⟪w,x-y⟫_ℂ = ⟪v,x⟫_ℂ - ⟪v,y⟫_ℂ * ⟪y,x⟫_ℂ := by
    simp only [w,inner_sub_right,inner_sub_left,inner_smul_left,inner_conj_symm,
      he_inner_one hy,mul_one,sub_self,sub_zero]
  rw [he, norm_sub_rev] at hi
  have hl : 1 - d^2/2 ≤ ‖⟪y,x⟫_ℂ‖ := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [norm_sub_sq (𝕜 := ℂ),inner_re_symm,hx,hy] at hh
    change 1 - 2 * (⟪y,x⟫_ℂ).re + 1 ≤ d^2 at hh
    exact le_trans (by linarith only [hh] : 1 - d^2/2 ≤ (⟪y,x⟫_ℂ).re) (Complex.re_le_norm _)
  have hh := norm_sub_norm_le (⟪v,y⟫_ℂ * ⟪y,x⟫_ℂ) ⟪v,x⟫_ℂ
  rw [norm_mul] at hh
  have ht := mul_le_mul (le_of_sq_le_sq h₁ (norm_nonneg _)) hl
    (by linarith only [h]) (norm_nonneg _)
  linarith only [hh,ht,hi]

theorem pair_lower (h : CoreBound 3 u φ) : 9682/10000 ≤ pairMass 3 φ := by
  obtain ⟨z,hz,hd⟩ := close h
  have hg : ‖hyd1sPair 3‖^2 = 1 := by
    rw [← LiBare.ggValue_eq,LiBare.ggValue,OAI.Coulomb.norm_toLp_sq_complex,LiBare.ggFn_mass]
  have ht := Li7.li_trial_moments.2.2
  rw [Li7.pairMass_bridge,li_pairMass_inner Li7.trial_rep] at ht
  have he := overlap_transfer (x := z • val u) (y := val Li7.trialU) (v := hyd1sPair 3)
    (a := 984347/1000000) (b := 17624/100000)
    (by rw [norm_smul,hz,one_mul,h.1]) Li7.trialU_norm hg hd
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [ht]) (by linarith only [ht])
  rw [inner_smul_right,norm_mul,hz,one_mul] at he
  rw [li_pairMass_inner h.2.2.2]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 2)
end LiCore

theorem li_core_moments (u : H1) (φ : Wave) (h : CoreBound 3 u φ) :
    9682/10000 ≤ pairMass 3 φ ∧ heOneElectronR2 φ ≤ 451/1000 ∧ heOneElectronR4 φ ≤ 3/4 :=
  ⟨LiCore.pair_lower h,LiCore.bounds h⟩

end
end AtomicIonization.Unconditional
