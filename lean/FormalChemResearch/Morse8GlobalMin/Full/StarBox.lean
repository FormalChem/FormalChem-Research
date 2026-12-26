module

public import FormalChemResearch.Morse8GlobalMin.Full.PhysicalBox

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition
set_option maxHeartbeats 1600000

def starLoss (m : ℕ) (e : Pair) (i : Fin 8) : ℚ :=
  ∑ f ∈ (incidentPairs {i}).erase e, if m.testBit (edgeIndex f) then -(3/10) else -1

def contracts (m : ℕ) (e : Pair) :=
  decide (-(39/10) ≤ starLoss m e e.1 ∨ -(39/10) ≤ starLoss m e e.2)

private theorem short_budget (prior : SevenFloor) {m : ℕ} {X : Shape} (h : Physical m X)
    (e : Pair) (he : e ∈ unorderedPairs 8) (hs : contracts m e = true) :
    morsePair 3 (morseDistance X e.1 e.2) ≤ -5899/10000 := by
  have H (i : Fin 8) (hi : e.1 = i ∨ e.2 = i) (hc : -(39/10) ≤ starLoss m e i) :
      morsePair 3 (morseDistance X e.1 e.2) ≤ -5899/10000 := by
    let F := GeneralSoundnessKernel.pairEnergy (morsePair 3) X
    have hl : (starLoss m e i:ℝ) ≤ ∑ f ∈ (incidentPairs {i}).erase e, F f := by
      unfold starLoss
      rw [Rat.cast_sum]
      apply Finset.sum_le_sum
      intro f hf
      have hm := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hf)).1
      split
      · rename_i ha
        have hw : f ∈ weak X := by rw [h.graph_eq]; exact Finset.mem_filter.mpr ⟨hm,ha⟩
        push_cast
        exact (Finset.mem_filter.mp hw).2
      · push_cast
        exact morsePair_ge_neg_one _ _
    have hh : e ∈ incidentPairs {i} := by
      rcases hi with hi|hi <;> simp [incidentPairs,he,hi]
    have hb : retainedEnergy (morsePair 3) X {i} + ∑ f ∈ incidentPairs {i}, F f = E X :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← Finset.sum_erase_add _ _ hh] at hb
    have hc' := (Rat.cast_le (K := ℝ)).mpr hc
    have hu := h.cap
    norm_num [target] at hu hc'
    change F e ≤ _
    linarith only [hl,hb,hc',hu,prior X h.free i]
  exact (of_decide_eq_true hs).elim (H _ (Or.inl rfl)) (H _ (Or.inr rfl))

private theorem short_window {r : ℝ} (hp : 0 < r) (hv : morsePair 3 r ≤ -5899/10000) :
    167/200 ≤ r ∧ r ≤ 1347/1000 := by
  have a (s : ℚ) (h : |3*(1-s)| ≤ 8) (he : -5899/10000 < (pairRange 10 s s).1) :
      morsePair 3 r < morsePair 3 s := by
    have h' := (Rat.cast_lt (K := ℝ)).mpr he
    push_cast at h'
    exact hv.trans_lt (h'.trans_le (pairRange_sound 10 s s h h _ ⟨le_rfl,le_rfl⟩).1)
  have hl := a (167/200) (by decide +kernel) (by decide +kernel)
  have hh := a (1347/1000) (by decide +kernel) (by decide +kernel)
  push_cast at hl hh
  constructor
  · by_contra! hn
    exact (not_lt_of_ge ((morsePair_strictAntiOn (by norm_num : (0:ℝ) < 3)).antitoneOn
      ⟨hp,by linarith⟩ (show (167:ℝ)/200 ∈ Set.Ioc (0:ℝ) 1 by norm_num) hn.le)) hl
  · by_contra! hn
    exact (not_lt_of_ge ((morsePair_strictMonoOn (by norm_num : (0:ℝ) < 3)).monotoneOn
      (show (1347:ℝ)/1000 ∈ Set.Ici (1:ℝ) by norm_num) (by change 1 ≤ r; linarith) hn.le)) hh

theorem star_window (prior : SevenFloor) {m : ℕ} {X : Shape} (h : Physical m X)
    (e : Pair) (he : e ∈ unorderedPairs 8) (hc : contracts m e = true) :
    167/200 ≤ morseDistance X e.1 e.2 ∧ morseDistance X e.1 e.2 ≤ 1347/1000 :=
  short_window (Real.sqrt_pos_of_pos (h.free _ _ (ne_of_lt (Finset.mem_filter.mp he).2)))
    (short_budget prior h e he hc)

def supportsRoot (m : ℕ) (b : Pair → ℚ × ℚ) :=
  decide (∀ e ∈ unorderedPairs 8,
    ((b e).1 ≤ (physicalBox m e).1 ∧ (physicalBox m e).2 ≤ (b e).2) ∨
    ((b e).1 ≤ (167/200)^2 ∧ (1347/1000)^2 ≤ (b e).2 ∧ contracts m e = true))

theorem support_sound (prior : SevenFloor) {m : ℕ} {X : Shape} (h : Physical m X)
    (b : Pair → ℚ × ℚ) (ok : supportsRoot m b = true) : onSupport b X := by
  intro e he
  rcases of_decide_eq_true ok e he with ⟨hl,hu⟩|⟨hl,hu,hc⟩
  · obtain ⟨ha,hb⟩ := root_support prior h e he
    exact ⟨(Rat.cast_le.mpr hl).trans ha,hb.trans (Rat.cast_le.mpr hu)⟩
  · have hp : 0 < morseDistance X e.1 e.2 :=
      Real.sqrt_pos_of_pos (h.free _ _ (ne_of_lt (Finset.mem_filter.mp he).2))
    obtain ⟨ha,hb⟩ := star_window prior h e he hc
    have hl' := (Rat.cast_le (K := ℝ)).mpr hl
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hl' hu'
    unfold edgeValue
    rw [← dist_sq]
    exact ⟨hl'.trans (pow_le_pow_left₀ (by norm_num) ha 2),(pow_le_pow_left₀ hp.le hb 2).trans hu'⟩

end Morse8
