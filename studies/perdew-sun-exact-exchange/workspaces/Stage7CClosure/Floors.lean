import Stage7CClosure.Profile
import Stage7CClosure.FloorData

noncomputable section
namespace Stage7C

def location (k : ℕ) : ℝ := k / (unitR : ℝ)
def Window.floor (w : Window) : ℝ := w.num / (w.den : ℝ)
theorem unit_pos : (0 : ℝ) < unitR := by exact_mod_cast (by decide +kernel : 0 < unitR)
theorem location_mono : StrictMono location :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) unit_pos

theorem left_eq (s : Segment) : s.left = location s.start := by
  have hp : (radix : ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : radix ≠ 0)
  unfold Segment.left Segment.start location unitR
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (radix : ℝ),
    mul_div_mul_right _ _ hp]

theorem right_eq (s : Segment) : s.right = location s.stop := by
  have hp : (radix : ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : radix ≠ 0)
  unfold Segment.right Segment.stop location unitR
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (radix : ℝ),
    mul_div_mul_right _ _ hp]

theorem endpoint_le {s : Segment} {w : Window} {k : ℕ} (hd : 0 < w.den)
    (hs : s.start < s.stop) (h1 : s.start ≤ k) (h2 : k ≤ s.stop)
    (hc : endpoint s w k = true) : w.floor ≤ s.line (location k) := by
  unfold endpoint at hc
  rw [decide_eq_true_eq] at hc
  have H := (Nat.cast_le (α := ℝ)).mpr hc
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2,
    Nat.cast_sub hs.le, Nat.cast_pow, Nat.cast_ofNat] at H
  have hd' : (0:ℝ) < w.den := by exact_mod_cast hd
  unfold Window.floor Segment.line
  rw [left_eq, right_eq, div_le_div_iff₀ hd' (sub_pos.mpr (location_mono hs))]
  have hu := unit_pos
  unfold location
  field_simp
  linarith only [H]

theorem piece_le {s : Segment} {w : Window} {a b : ℕ}
    (hd : 0 < w.den) (h1 : s.start ≤ a) (h2 : b ≤ s.stop) (hlt : a < b)
    (ha : endpoint s w a = true) (hb : endpoint s w b = true)
    (u : ℝ) (hu : u ∈ Set.Ioc (location a) (location b)) : w.floor ≤ s.value u := by
  have hs := h1.trans_lt (hlt.trans_le h2)
  have hl := endpoint_le hd hs h1 (hlt.le.trans h2) ha
  have hr := endpoint_le hd hs (h1.trans hlt.le) h2 hb
  have hu' : u ∈ Set.Ioc s.left s.right := by
    rw [left_eq,right_eq]
    exact ⟨(location_mono.monotone h1).trans_lt hu.1, hu.2.trans (location_mono.monotone h2)⟩
  rw [Segment.value, Set.indicator_of_mem hu']
  have hp : 0 < s.right - s.left := sub_pos.mpr (hu'.1.trans_le hu'.2)
  unfold Segment.line at *
  rcases le_total (s.x : ℝ) s.y with h | h
  · refine hl.trans (div_le_div_of_nonneg_right ?_ hp.le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu.1.le)]
  · refine hr.trans (div_le_div_of_nonneg_right ?_ hp.le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu.2)]

def Floors (h : ℝ → ℝ) : ℕ → List Window → Prop
  | lo, [] => lo = 768 * unitR
  | lo, w :: ws => lo < w.hi ∧
    (∀ u ∈ Set.Ioc (location lo) (location w.hi), w.floor ≤ h u) ∧ Floors h w.hi ws

theorem floors_mono {h g : ℝ → ℝ} {lo : ℕ} {ws : List Window} (he : ∀ u, h u ≤ g u)
    (hf : Floors h lo ws) : Floors g lo ws := by
  induction ws generalizing lo with
  | nil => exact hf
  | cons w ws ih =>
    rw [Floors] at hf ⊢
    exact ⟨hf.1, fun u hu => (hf.2.1 u hu).trans (he u), ih hf.2.2⟩

theorem price_mono (s : Segment) (ss : List Segment) (u : ℝ) : price ss u ≤ price (s::ss) u := by
  have ht := price_nonneg [s] u
  simp only [price,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero] at *
  exact le_add_of_nonneg_left ht

theorem sweep_sound {n lo : ℕ} {ss : List Segment} {ws : List Window}
    (hc : sweep n lo ss ws = true) : Floors (price ss) lo ws := by
  induction n generalizing lo ss ws with
  | zero =>
    cases ws with
    | nil => simpa [Floors,sweep] using hc
    | cons => simp [sweep] at hc
  | succ n ih =>
    cases ws with
    | nil => simpa [Floors,sweep] using hc
    | cons w ws =>
      cases ss with
      | nil => simp [sweep] at hc
      | cons s ss =>
        simp only [sweep, Bool.and_eq_true, decide_eq_true_eq, lt_min_iff] at hc
        obtain ⟨⟨⟨⟨⟨hd,hs⟩,⟨h1,h2⟩⟩,ha⟩,hb⟩,h⟩ := hc
        have front (u : ℝ) (hu : u ∈ Set.Ioc (location lo) (location (min s.stop w.hi))) :
            w.floor ≤ price (s::ss) u :=
          (piece_le hd hs (min_le_left _ _) (lt_min h1 h2) ha hb u hu).trans
            (le_add_of_nonneg_right (price_nonneg ss u))
        rw [Floors]
        by_cases hlt : s.stop < w.hi
        · rw [ite_eq_left hlt] at h
          have hh := floors_mono (price_mono s ss) (ih h)
          rw [Floors] at hh
          refine ⟨h2, ?_, hh.2.2⟩
          intro u hu
          rcases le_or_gt u (location s.stop) with hu' | hu'
          · rw [min_eq_left hlt.le] at front
            exact front u ⟨hu.1,hu'⟩
          · exact hh.2.1 u ⟨hu',hu.2⟩
        · rw [ite_eq_right hlt] at h
          rw [min_eq_right (not_lt.mp hlt)] at front
          refine ⟨h2, front, ?_⟩
          split at h
          · exact floors_mono (price_mono s ss) (ih h)
          · exact ih h

theorem floors : Floors profile 0 windows := by
  refine floors_mono ?_ (sweep_sound sweep_ok)
  intro u
  unfold profile
  split
  · rename_i h
    subst u
    have hz (l : List Segment) : price l 0 = 0 := by
      induction l with
      | nil => rfl
      | cons s l ih =>
        change s.value 0 + price l 0 = 0
        have h : 0 ∉ Set.Ioc s.left s.right :=
          fun h => not_lt_of_ge (by unfold Segment.left; positivity) h.1
        rw [Segment.value, Set.indicator_of_notMem h, ih, add_zero]
    rw [hz]
    positivity
  · exact le_rfl

end Stage7C
