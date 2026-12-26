module

public import FormalChemResearch.Morse8GlobalMin.Full.Diameter
public import FormalChemResearch.Morse8GlobalMin.Full.Physical

@[expose] public section


/-! Exact squared-distance supports for the physical root cell. The two
endpoints bracketing the long weak-edge threshold differ by one dyadic unit. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def longLo : ℚ := 2344210395100491835277389930072356637110384162349 / 2^160
def longHi : ℚ := 2344210395100491835277389930072356637110384162350 / 2^160

theorem long_bracket : morsePair 3 longLo < -(3/10) ∧ -(3/10) ≤ morsePair 3 longHi := by
  have hlo : (pairRange 26 longLo longLo).2 < -(3/10) := by decide +kernel
  have hhi : -(3/10) ≤ (pairRange 26 longHi longHi).1 := by decide +kernel
  have h₁ := (pairRange_sound 26 longLo longLo (by decide +kernel) (by decide +kernel)
    _ ⟨le_rfl,le_rfl⟩).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr hlo)
  have h₂ := ((Rat.cast_le (K := ℝ)).mpr hhi).trans
    (pairRange_sound 26 longHi longHi (by decide +kernel) (by decide +kernel) _ ⟨le_rfl,le_rfl⟩).1
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

def physicalBox (m : ℕ) (e : Pair) : ℚ × ℚ :=
  if m.testBit (edgeIndex e) then (longLo^2,(1265/512)^2)
  else ((3987/5000)^2,longHi^2)

def onSupport (b : Pair → ℚ × ℚ) (X : Shape) : Prop :=
  ∀ e ∈ unorderedPairs 8, ((b e).1:ℝ) ≤ edgeValue X e ∧ edgeValue X e ≤ ((b e).2:ℝ)

theorem root_support (prior : SevenFloor) {m : ℕ} {X : Shape} (h : Physical m X) :
    onSupport (physicalBox m) X := by
  intro e he
  have hn := ne_of_lt (Finset.mem_filter.mp he).2
  have hs := h.separated _ _ hn
  have hw : m.testBit (edgeIndex e) = true ↔ -(3/10) ≤ morsePair 3 (morseDistance X e.1 e.2) := by
    have hg : e ∈ graph m ↔ m.testBit (edgeIndex e) = true := by
      rw [graph,Finset.mem_filter,and_iff_right he]
    rw [← hg,← h.graph_eq,weak,weakPairs,Finset.mem_filter,and_iff_right he]
    rfl
  have hp : 0 ≤ morseDistance X e.1 e.2 := Real.sqrt_nonneg _
  have hm := (morsePair_strictMonoOn (by norm_num : (0:ℝ)<3)).monotoneOn
  unfold physicalBox edgeValue
  rw [← dist_sq]
  split
  · rename_i he'
    have hv := hw.mp he'
    have hr : (longLo:ℝ) ≤ morseDistance X e.1 e.2 := by
      by_contra! hh
      have hl : 1 ≤ morseDistance X e.1 e.2 :=
        le_trans (by norm_num [weakRadius]) (long_weak _ hs hv)
      exact (not_lt_of_ge hv) ((hm hl (hl.trans hh.le) hh.le).trans_lt long_bracket.1)
    push_cast
    exact ⟨pow_le_pow_left₀ (by norm_num [longLo]) hr 2,
      pow_le_pow_left₀ hp (diameter_eight prior h.free h.cap hn).le 2⟩
  · rename_i he'
    have hr : morseDistance X e.1 e.2 ≤ (longHi:ℝ) := by
      by_contra! hh
      have hl : 1 ≤ (longHi:ℝ) := by norm_num [longHi]
      exact he' (hw.mpr (long_bracket.2.trans (hm hl (hl.trans hh.le) hh.le)))
    push_cast
    exact ⟨pow_le_pow_left₀ (by norm_num) hs 2,pow_le_pow_left₀ hp hr 2⟩

end Morse8
