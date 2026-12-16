import Stage7CClosure.Sign80Nodes

noncomputable section
namespace Stage7C.Sign80.Packed
open Phase PerdewSunSchurPSD6
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem sign_of_net {z : S6Box} {s : Strip} {w : Sample} {e M : ℝ}
    (hb : band s ∈ spec.bands) (hz : z ∈ (band s).boxes)
    (hs : Mass.strip s = true) (he : 0 ≤ e) (hm : M + z.rem + 34 * e ≤ 0)
    (hw : ∀ i j, (w.net i j : ℝ) ≤ M)
    (hn : ∀ i j, |complexScaledSmoothResidual certificate spec.alpha
      (physNode z.ta z.tb i) (physNode z.uc z.ud j) -
      w.hat (physNode z.ta z.tb i) (physNode z.uc z.ud j) - grid w.net i j| ≤ e)
    (hp : ∀ t u : ℝ, (z.ta:ℝ) < t → t ≤ z.tb → (z.uc:ℝ) < u → u ≤ z.ud →
       w.hat t u ≤ profile u + t^6 * profile (t*u)) : LeafNonpos z := by
  intro t u ht ht' hu hu'
  obtain ⟨ha,hab,_,hc,hcd⟩ := corners hb hz
  have ht0 := ha.trans ht
  have hu0 := hc.trans_lt hu
  have hr : 0 < s6DctRt z.ta := div_pos ha two_pos
  have hr' : 0 < s6DctRu false rMin z.uc := s6DctRu_pos (by norm_num [rMin]) false
  have hα : (0:ℝ) ≤ spec.alpha := by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le
  have hM : 0 ≤ s6PanelM certificate spec.alpha z.tb z.ud z.uc rMin false := by
    unfold s6PanelM
    refine s6EnvM_nonneg (s6EnvOfSpec_base_nonneg certificate (ha.trans hab).le)
      (s6EnvOfSpec_slope_nonneg certificate hα (ha.trans hab).le)
      (add_nonneg (hc.trans hcd.le) hr'.le)
  have hh := envelope hb hz
  have hd := s6Dct_phys_subbox_bound_proved false hab hcd hr hr' hM
    (complexScaledSmoothResidual certificate spec.alpha) hh.1 hh.2
    w.sd w.yd w.ss w.ys (grid w.net) (fun _ _ => e) hn (fun _ _ => he)
    M (param z.ta z.tb) (param z.uc z.ud) 16 16 (control w.net M) (control_le hw)
    (param_zero _ _) (param_one _ _) (param_zero _ _) (param_one _ _)
    (grid_bernstein _ _ _ _ _ _) (t := t) (u := u) ⟨ht.le,ht'⟩ ⟨hu.le,hu'⟩
  have hnoise : 2 * Real.sqrt (∑ _ : Fin 17, ∑ _ : Fin 17, e^2) = 34 * e := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show ((17:ℕ):ℝ) * (((17:ℕ):ℝ) * e^2) = (17*e)^2 by push_cast; ring,
      Real.sqrt_sq (show 0 ≤ 17*e from mul_nonneg (by norm_num) he)]
    ring
  rw [s6DctRemainder_std,hnoise] at hd
  have hrem := Mass.strip_sound hb hz hs
  have hfee := hp t u ht ht' hu hu'
  unfold Sample.hat at hfee
  unfold remainder at hrem
  rw [complexResidual_eq_scaled certificate _ profile ht0 hu0, mul_div_cancel₀ _ hu0.ne']
  linarith only [hd,hrem,hfee,hm,show 0 ≤ eps by unfold eps; positivity]

theorem signed_panel {s : Strip} {ds : List Data} {is : List (ℕ × ℕ)}
    (hb : band s ∈ spec.bands) (hs : Mass.strip s = true)
    (hc : side s.left s.right ds is = true)
    (hv : ∀ i : Fin 17, ValidRow s.left s.right ds i.val)
    {d : Data} (hd : d ∈ ds) (hz : d.box s.left s.right ∈ (band s).boxes) :
    LeafNonpos (d.box s.left s.right) := by
  obtain ⟨j,k,hp,hn,hm⟩ := side_mem hd hc
  obtain ⟨ha,_,_,hu,hu'⟩ := corners hb hz
  refine sign_of_net (w := d.sample) (e := error d) (M := -(d.cell.negTop:ℝ)/2^100)
    hb hz hs (nn _) ?_ (onNet_le hn) (fun i l => nodes i l hd (hv i) hu') ?_
  · simp only [Data.box,box,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
    linarith only [allowance_le d hm]
  intro t u ht ht' hl hr
  have ht0 := ha.trans ht
  have hu0 := hu.trans_lt hl
  have h1 : (d.sd:ℝ)*u + d.yd ≤ profile u :=
    price_le (a := radius d.lo) (b := radius d.cell.hi) (i := j)
      (Bool.and_eq_true_iff.mp hp).1 hl hr hu0
  have h2 : (d.ss:ℝ)*(t*u) + d.ys ≤ profile (t*u) := by
    apply price_le (a := scale s.left * radius d.lo) (b := scale s.right * radius d.cell.hi)
      (i := k) (Bool.and_eq_true_iff.mp hp).2 _ _ (mul_pos ht0 hu0)
    · rw [Rat.cast_mul]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht hl.le ha.le hu0
    · rw [Rat.cast_mul]
      exact mul_le_mul ht' hr hu0.le (ht0.le.trans ht')
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg ht0.le 6))

end Stage7C.Sign80.Packed
