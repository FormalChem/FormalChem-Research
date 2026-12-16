import Stage7CClosure.PhaseEnvelopeBound
import Stage7CClosure.PhaseFaces

noncomputable section
namespace Stage7C.Phase.Envelope
open PerdewSunSchurPSD6
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

def cost (z : S6Box) :=
  let M := s6PanelM certificate spec.alpha z.tb z.ud z.uc r false
  4 * M * (((z.tb:ℝ)-z.ta)/(4*s6DctRt z.ta))^17 +
    24 * M * (((z.ud:ℝ)-z.uc)/(4*s6DctRu false r z.uc))^17 + 34 * eps

theorem sufficient {b : S6Band} (hb : b ∈ spec.bands) {z : S6Box} (hz : z ∈ b.boxes)
    {w : Sample} (hd : lineOK z.uc z.ud w.sd w.yd = true)
    (hs : lineOK (z.ta*z.uc) (z.tb*z.ud) w.ss w.ys = true)
    (hn : ∀ i j, w.nodeOK z i j)
    (hc : ∀ i j, (w.net i j : ℝ) ≤ s6Eval z.poly 0 0)
    (herr : cost z ≤ z.rem) : LeafBound z := by
  intro t u ht ht' hu hu'
  obtain ⟨ha,hab,_,h0,hcd⟩ := corners hb hz
  have hp := ha.trans ht
  have hq := h0.trans_lt hu
  have hr : 0 < s6DctRt z.ta := div_pos ha two_pos
  have hu₀ : 0 < s6DctRu false r z.uc := s6DctRu_pos (by norm_num [r]) false
  have hα : (0:ℝ) ≤ spec.alpha := by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le
  have hM : 0 ≤ s6PanelM certificate spec.alpha z.tb z.ud z.uc r false := by
    unfold s6PanelM
    refine s6EnvM_nonneg (s6EnvOfSpec_base_nonneg certificate (ha.trans hab).le)
      (s6EnvOfSpec_slope_nonneg certificate hα (ha.trans hab).le)
      (add_nonneg (h0.trans hcd.le) hu₀.le)
  have he := large_radius hb hz
  let U := s6Eval z.poly 0 0
  have h := s6Dct_phys_subbox_bound_proved false hab hcd hr hu₀ hM
    (complexScaledSmoothResidual certificate spec.alpha) he.1 he.2
    w.sd w.yd w.ss w.ys (grid w.net) (fun _ _ => eps) hn (fun _ _ => by unfold eps; positivity)
    U (param z.ta z.tb) (param z.uc z.ud) 16 16 (Stage7C.control w.net U) (control_le hc)
    (param_zero _ _) (param_one _ _) (param_zero _ _) (param_one _ _)
    (grid_bernstein _ _ _ _ _ _) (t := t) (u := u) ⟨ht.le,ht'⟩ ⟨hu.le,hu'⟩
  rw [s6DctRemainder_std,noise] at h
  have hu₁ := line_sound hd (u := u) ⟨hu.le,hu'⟩ h0
  have hu₂ := line_sound hs (u := t*u) (by
    rw [Rat.cast_mul,Rat.cast_mul]
    exact ⟨mul_le_mul ht.le hu.le h0 hp.le, mul_le_mul ht' hu' hq.le (ha.trans hab).le⟩)
    (by rw [Rat.cast_mul]; exact mul_nonneg ha.le h0)
  have hhat := add_le_add hu₁ (mul_le_mul_of_nonneg_left hu₂ (pow_nonneg hp.le 6))
  rw [complexResidual_eq_scaled certificate _ profile hp hq, mul_div_cancel₀ _ hq.ne',
    constant_poly hb hz t u]
  have hbound := h.trans (add_le_add (le_refl U) herr)
  unfold U at hbound
  linarith only [hbound,hhat]

abbrev first125 := sample125.box 1544252856 1628138936

theorem cost125 : cost first125 ≤ first125.rem := by
  let u := (1628138936:ℝ)/2^31
  let b : ℕ := 3*1628138936*2^320
  have hb : 0 < Dyad.val b := by norm_num [Dyad.val,Dyad.D,b]
  have hq : 3/2*u = Dyad.val b := by norm_num [Dyad.val,Dyad.D,b,u]
  have he := hermite_linear hb hq (by decide +kernel)
  have hm := panel (u := u) (d := 1/4096) (by norm_num [u]) (by norm_num [u])
    (by norm_num) he
  have ha : (first125.ta:ℝ) = 1544252856/2^31 := by
    change (scale 1544252856 : ℝ) = _
    norm_num [scale]
  have hu : (first125.tb:ℝ) = u := by
    change (scale 1628138936 : ℝ) = _
    norm_num [scale,u]
  have hc : (first125.uc:ℝ) = 0 := by
    change (radius 0 : ℝ) = _
    norm_num [radius]
  have hd : (first125.ud:ℝ) = 1/4096 := by
    change (radius 32 : ℝ) = _
    norm_num [radius]
  have hr : (first125.rem:ℝ) = 6774907487148002898/2^100 := by
    change (↑(((6774907487148002898:ℕ):ℚ)/2^100:ℚ):ℝ) = _
    norm_num
  unfold cost
  dsimp only
  rw [ha,hu,hc,hd,hr]
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)) ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 24)) ?_))
    (le_refl (34*eps))) ?_ <;> norm_num [s6DctRt,s6DctRu,r,u,eps]

theorem leaf125_of_nodes (hn : ∀ i j, sample125.sample.nodeOK first125 i j) :
    LeafBound first125 := by
  have hb : band Signed.signed125.1.1.1 ∈ spec.bands := at_index 125 (by decide +kernel)
  obtain ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp prices125
  refine sufficient hb member125 ?_ ?_ hn ?_ cost125
  · change lineOK (radius 0) _ sample125.sd sample125.yd = true
    rw [show radius 0 = 0 by simp [radius]]
    exact price0_sound hd
  · change lineOK (_ * radius 0) _ sample125.ss sample125.ys = true
    rw [show radius 0 = 0 by simp [radius],mul_zero]
    exact price0_sound hs
  · intro i j
    simpa [Data.sample,Data.panel,first125,Data.box,box,s6Eval,s6TermEval,neg_div]
      using onNet_le controls125 i j

end Stage7C.Phase.Envelope
