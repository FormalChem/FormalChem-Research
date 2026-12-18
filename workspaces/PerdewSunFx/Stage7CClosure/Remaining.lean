import Stage7CClosure.SampleEval
import Stage7CClosure.InteriorLeaves

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6 Dyad

/-- Only boxes with no direct enclosure need a sample. -/
theorem leaf_of_sample {b : S6Band} (hb : b ∈ spec.bands) {z : S6Box} (hz : z ∈ b.boxes)
    {w : Sample} (hw : SampleOK w z) : LeafBound z := by
  intro t u ht ht' hu hu'
  obtain ⟨ha,hab,_,hc,hcd⟩ := corners hb hz
  have hp := ha.trans ht
  have hq := hc.trans_lt hu
  have hr : 0 < s6DctRt z.ta := div_pos ha two_pos
  have hs : 0 < s6DctRu false rMin z.uc := s6DctRu_pos (by norm_num [rMin]) false
  have hα : (0:ℝ) ≤ spec.alpha := by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le
  have hM : 0 ≤ s6PanelM certificate spec.alpha z.tb z.ud z.uc rMin false := by
    unfold s6PanelM
    refine s6EnvM_nonneg (s6EnvOfSpec_base_nonneg certificate (ha.trans hab).le)
      (s6EnvOfSpec_slope_nonneg certificate hα (ha.trans hab).le)
      (add_nonneg (hc.trans hcd.le) hs.le)
  have he := envelope hb hz
  let U := s6Eval z.poly 0 0
  have hd := s6Dct_phys_subbox_bound_proved false hab hcd hr hs hM
    (complexScaledSmoothResidual certificate spec.alpha) he.1 he.2
    w.sd w.yd w.ss w.ys (grid w.net) (fun _ _ => eps) hw.nodes (fun _ _ => by unfold eps; positivity)
    U (param z.ta z.tb) (param z.uc z.ud) 16 16 (control w.net U) (control_le hw.controls)
    (param_zero _ _) (param_one _ _) (param_zero _ _) (param_one _ _)
    (grid_bernstein _ _ _ _ _ _) (t := t) (u := u) ⟨ht.le,ht'⟩ ⟨hu.le,hu'⟩
  rw [s6DctRemainder_std,noise] at hd
  have hu₁ := line_sound hw.direct (u := u) ⟨hu.le,hu'⟩ hc
  have hu₂ := line_sound hw.scaled (u := t*u) (by
    rw [Rat.cast_mul,Rat.cast_mul]
    exact ⟨mul_le_mul ht.le hu.le hc hp.le, mul_le_mul ht' hu' hq.le (ha.trans hab).le⟩)
    (by rw [Rat.cast_mul]; exact mul_nonneg ha.le hc)
  have hhat := add_le_add hu₁ (mul_le_mul_of_nonneg_left hu₂ (pow_nonneg hp.le 6))
  rw [complexResidual_eq_scaled certificate _ profile hp hq, mul_div_cancel₀ _ hq.ne',
    constant_poly hb hz t u]
  have hbound := hd.trans (add_le_add (le_refl U) hw.error)
  unfold U at hbound
  linarith only [hbound,hhat]

theorem remaining_of_checks (w : S6Box → Sample)
    (h : ∀ r ∈ checkedRows, ∀ z ∈ selected false r, Reflect.sampleCheck z (w z) = true) :
    RemainingInterior := by
  intro r hr z hz
  exact leaf_of_sample (row_band hr) ((row_partition r z).mpr (.inr hz))
    (Reflect.sample_sound (h r hr z hz))

theorem bridge_of_remaining (h : RemainingInterior) :
    S7BridgeOK certificate spec profile (windows.map panel) C :=
  ⟨profile_nonneg,profile_integral.1,interior_of_remaining h,tail_unconditional,small,budget⟩

variable {N : ℕ}

theorem exchange_of_remaining (h : RemainingInterior) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  s7_global_exchange_bound_real γ (bridge_of_remaining h) hρ

theorem unpolarized_of_remaining (h : RemainingInterior) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  s7_unpolarized_exchange_bound γ (bridge_of_remaining h) hρ

end Stage7C
