import Stage7CClosure.Minorants
import Stage7CClosure.Bernstein
import Stage7CClosure.Small
import Stage7BridgeRepair.S7Assembly

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

theorem corners {b : S6Band} (hb : b ∈ spec.bands) {z : S6Box} (hz : z ∈ b.boxes) :
    0 < (z.ta : ℝ) ∧ (z.ta : ℝ) < z.tb ∧ (z.tb : ℝ) ≤ 1 ∧
    0 ≤ (z.uc : ℝ) ∧ (z.uc : ℝ) < z.ud := by
  have h := List.all_eq_true.mp (compactInteriorOK_bands compact_ok) b hb
  obtain ⟨hv,hl,hr,_⟩ := bandCheck_boxes h z hz
  have hm : (b.tlo,b.thi) ∈ spec.bands.map (fun d => (d.tlo,d.thi)) :=
    List.mem_map.mpr ⟨b,hb,rfl⟩
  have ht : spec.t0 ≤ b.tlo := chainCheck_fst_ge _ _ _ tree_ok _ hm
  have ht' : b.thi ≤ 1 := chainCheck_snd_le _ _ _ tree_ok _ hm
  have hu : z.uc < z.ud := chainCheck_strict _ _ _ (bandCheck_chain h) (z.uc,z.ud)
    (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [hl,hr]
  exact ⟨by exact_mod_cast (compactInteriorOK_t0_pos compact_ok).trans_le ht,
    by exact_mod_cast bandCheck_tlo_lt h, by exact_mod_cast ht',
    by exact_mod_cast ((s6Box_valid_iff z).mp hv).2.2.1, by exact_mod_cast hu⟩

theorem constant_poly {b : S6Band} (hb : b ∈ spec.bands) {z : S6Box}
    (hz : z ∈ b.boxes) (t u : ℝ) : s6Eval z.poly t u = s6Eval z.poly 0 0 := by
  change b ∈ strips.map band at hb
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
  suffices ∀ lo cs, z ∈ boxes (scale s.left) (scale s.right) lo cs →
      s6Eval z.poly t u = s6Eval z.poly 0 0 from this 0 s.cells hz
  intro lo cs
  induction cs generalizing lo with
  | nil => simp [boxes]
  | cons c cs ih =>
    rw [boxes, List.mem_cons]
    rintro (rfl | hm)
    · simp [box, s6Eval, s6TermEval]
    · exact ih _ hm

def rMin : ℝ := 7 / 4000
def eps : ℝ := 1 / 2^96

theorem envelope {b : S6Band} (hb : b ∈ spec.bands) {z : S6Box} (hz : z ∈ b.boxes) :
    PhysEnvelope (complexScaledSmoothResidual certificate spec.alpha)
      z.ta z.tb z.uc z.ud (s6DctRt z.ta) (s6DctRu false rMin z.uc)
      (s6PanelM certificate spec.alpha z.tb z.ud z.uc rMin false) := by
  obtain ⟨ht,ht',ht1,hu,hu'⟩ := corners hb hz
  refine complexScaledSmoothResidual_holomorphic_envelope certificate false
    (by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le) ht ht' ht1 hu hu'
      (by norm_num [rMin]) ?_ ?_
  · intro i
    change 2 * rateE i * (7/4000)^2 ≤ 1
    linarith only [(rateE_range i).2]
  · intro i
    change rateY i * (7/4000) ≤ 1
    linarith only [y_max i]

structure Sample where
  sd : ℚ
  yd : ℚ
  ss : ℚ
  ys : ℚ
  net : Controls

def Sample.hat (w : Sample) (t u : ℝ) :=
  w.sd * u + w.yd + t^6 * (w.ss * (t*u) + w.ys)

def Sample.nodeOK (w : Sample) (z : S6Box) (i j : Fin 17) : Prop :=
  let t := physNode z.ta z.tb i
  let u := physNode z.uc z.ud j
  |complexScaledSmoothResidual certificate spec.alpha t u - w.hat t u - grid w.net i j| ≤ eps

def remainder (z : S6Box) : ℝ :=
  let M := s6PanelM certificate spec.alpha z.tb z.ud z.uc rMin false
  4 * M * (((z.tb:ℝ) - z.ta) / (4 * s6DctRt z.ta)) ^ 17 +
    24 * M * (((z.ud:ℝ) - z.uc) / (4 * s6DctRu false rMin z.uc)) ^ 17 + 34 * eps

structure SampleOK (w : Sample) (z : S6Box) : Prop where
  direct : lineOK z.uc z.ud w.sd w.yd = true
  scaled : lineOK (z.ta*z.uc) (z.tb*z.ud) w.ss w.ys = true
  nodes : ∀ i j, w.nodeOK z i j
  controls : ∀ i j, (w.net i j : ℝ) ≤ s6Eval z.poly 0 0
  error : remainder z ≤ z.rem

def InteriorChecks : Prop :=
  ∃ w : S6Box → Sample, ∀ b ∈ spec.bands, ∀ z ∈ b.boxes, SampleOK (w z) z

theorem noise :
    2 * Real.sqrt (∑ _ : Fin 17, ∑ _ : Fin 17, eps^2) = 34 * eps := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((17:ℕ):ℝ) * (((17:ℕ):ℝ) * eps^2) = (17*eps)^2 by push_cast; ring,
    Real.sqrt_sq (by unfold eps; positivity)]
  ring

theorem interior (hc : InteriorChecks) : S7CompactInteriorOK certificate spec profile := by
  obtain ⟨w,h⟩ := hc
  apply s7_compactInterior_of_enclosures compact_ok
  let U (z : S6Box) := s6Eval z.poly 0 0
  let cc (z : S6Box) := fun k l => min (control (w z).net (U z) k l) (U z)
  refine compactInterior_of_phys_dct certificate spec compact_ok profile false rMin
    (by unfold rMin; positivity) (fun _ hb _ hz => (corners hb hz).1)
    (fun z => (w z).sd) (fun z => (w z).yd) (fun z => (w z).ss) (fun z => (w z).ys)
    (fun b hb z hz _ hu => line_sound (h b hb z hz).direct hu (corners hb hz).2.2.2.1) ?_
    (fun z => grid (w z).net) (fun _ _ _ => eps) (fun _ _ _ => by unfold eps; positivity)
    U (fun z => param z.ta z.tb) (fun z => param z.uc z.ud) 16 16 cc
    (fun _ _ _ => min_le_right _ _) (fun _ _ _ _ => param_zero _ _)
    (fun _ _ _ _ => param_one _ _) (fun _ _ _ _ => param_zero _ _)
    (fun _ _ _ _ => param_one _ _) ?_ (fun b hb z hz => (h b hb z hz).nodes)
    (fun _ hb _ hz => envelope hb hz) ?_
  · intro b hb z hz t ht u hu
    obtain ⟨ha,_,_,hu0,_⟩ := corners hb hz
    refine line_sound (h b hb z hz).scaled ?_ ?_
    · rw [Rat.cast_mul, Rat.cast_mul]
      exact ⟨mul_le_mul ht.1 hu.1 hu0 (ha.le.trans ht.1),
        mul_le_mul ht.2 hu.2 (hu0.trans hu.1) (ha.le.trans (ht.1.trans ht.2))⟩
    · rw [Rat.cast_mul]
      exact mul_nonneg ha.le hu0
  · intro b hb z hz t u
    have he : cc z = control (w z).net (U z) := by
      funext k l
      exact min_eq_left (control_le (h b hb z hz).controls k l)
    rw [he]
    exact grid_bernstein _ _ _ _ _ _ _ _
  · intro b hb z hz t u _ _ _ _
    rw [s6DctRemainder_std, noise, constant_poly hb hz t u]
    exact add_le_add le_rfl (h b hb z hz).error

end Stage7C
