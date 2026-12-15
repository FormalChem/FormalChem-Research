import Stage7CClosure.InteriorGrid
import Stage7CClosure.Floors
import Stage7CClosure.Minorants

noncomputable section
namespace Stage7C.Dyad

def pos (k : ℕ) : ℝ := k / 2^17

theorem endpoint_eq (i : ℕ) : location (endpointN i) = pos (edge i) := by
  have hp : (radix : ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : radix ≠ 0)
  unfold location endpointN unitR pos
  push_cast
  field_simp
  ring

theorem bins_floor : Floors profile (endpointN 0) (bins 0 nBins) := by
  refine floors_mono ?_ (sweep_sound bins_ok)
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
        rw [Segment.value, Set.indicator_of_notMem h, ih, zero_add]
    rw [hz]
    positivity
  · exact le_rfl

theorem bin_at {a n : ℕ} (hf : Floors profile (endpointN a) (bins a n))
    (i : ℕ) (hl : a ≤ i) (hu : i < a+n) {u : ℝ}
    (h : u ∈ Set.Ioc (pos (edge i)) (pos (edge (i+1)))) :
    (level i : ℝ) / 2^120 ≤ profile u := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [bins,List.range'_succ,List.map_cons,Floors] at hf
    rcases eq_or_lt_of_le hl with rfl | h'
    · rw [← endpoint_eq, ← endpoint_eq] at h
      simpa only [Window.floor,windowAt,Nat.cast_pow,Nat.cast_ofNat] using hf.2.1 u h
    · exact ih (a := a+1) hf.2.2 (by omega) (by omega)

theorem span_floor {i n h : ℕ} (hstop : i+n ≤ nBins)
    (hc : each (fun k => decide (h ≤ level (i+k))) n = true) {u : ℝ}
    (hu : pos (edge i) < u) (hu' : u ≤ pos (edge (i+n))) :
    (h : ℝ) / 2^120 ≤ profile u := by
  induction n with
  | zero => exact False.elim ((not_lt_of_ge hu') hu)
  | succ n ih =>
    rw [each,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt u (pos (edge (i+n))) with h1 | h1
    · exact ih (by omega) hc.1 h1
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc.2)
        (by positivity : (0:ℝ) ≤ 2^120)).trans
        (bin_at bins_floor (i+n) (Nat.zero_le _) (by omega) ⟨h1,hu'⟩)

theorem price_sound {lo hi word : ℕ} (hp : priceOK lo hi word = true) {u : ℝ}
    (hu : pos lo < u) (hu' : u ≤ pos hi) :
    (limb word 120 0 : ℝ) / 2^120 ≤ profile u := by
  simp only [priceOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rcases hp with he | ⟨⟨⟨hs,rfl⟩,rfl⟩,hh⟩
  · rw [he,Nat.cast_zero,zero_div]; exact profile_nonneg _
  · exact span_floor hs hh hu hu'

end Stage7C.Dyad
