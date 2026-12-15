import Stage7CClosure.LocalPrice
import Stage7CClosure.InteriorPrice

noncomputable section
namespace Stage7C.Dyad

theorem local_floor_le {lo : ℕ} {w : Window} {ss : List Segment} (hd : 0 < w.den)
    (h : localFloor w lo ss = true) {u : ℝ} (hl : location lo < u) (hr : u ≤ location w.hi) :
    w.floor ≤ price ss u := by
  induction ss generalizing lo with
  | nil => simp [localFloor] at h
  | cons s ss ih =>
    simp only [localFloor, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,he⟩,hf⟩ := h
    rcases le_or_gt u (location (min s.stop w.hi)) with hu | hu
    · exact (piece_le hd ha (min_le_left _ _) hb hc he u ⟨hl,hu⟩).trans
        (le_add_of_nonneg_right (price_nonneg ss u))
    · have hx : ¬ w.hi ≤ s.stop := by
        intro hs
        rw [min_eq_right hs] at hu
        exact hu.not_ge hr
      exact (ih (hf.resolve_left hx) hu).trans (price_mono s ss u)

theorem price_drop (n : ℕ) (ss : List Segment) (u : ℝ) : price (ss.drop n) u ≤ price ss u := by
  induction n generalizing ss with
  | zero => exact le_rfl
  | succ k ih =>
    cases ss with
    | nil => simp
    | cons s ss => exact (ih ss).trans (price_mono s ss u)

theorem atRadius_eq (v : ℕ) : location (atRadius v) = pos v := by
  have hp : (radix : ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : radix ≠ 0)
  unfold location atRadius unitR pos
  push_cast
  field_simp
  ring

theorem local_price_sound {lo hi word : ℕ} (hw : localPrice lo hi word = true) {u : ℝ}
    (hu : pos lo < u) (hu' : u ≤ pos hi) :
    (limb word 120 0 : ℝ) / 2^120 ≤ profile u := by
  unfold localPrice at hw
  split at hw
  · exact price_sound hw hu hu'
  have hp : 0 < u := lt_of_le_of_lt (by unfold pos; positivity) hu
  rw [profile, ite_eq_right hp.ne']
  rw [← atRadius_eq] at hu hu'
  have h := local_floor_le (by decide : 0 < (2:ℕ)^120) hw hu hu'
  exact le_trans (by simpa only [Window.floor,Nat.cast_pow,Nat.cast_ofNat] using h)
    (price_drop _ _ _)

end Stage7C.Dyad
