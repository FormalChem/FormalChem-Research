module

public import FormalChemResearch.Morse8GlobalMin.Full.FineCurve
public import FormalChemResearch.Morse8GlobalMin.Full.Retained
public import FormalChemResearch.Morse8GlobalMin.Full.GramStress

@[expose] public section


/-! A finite family of integral Gram multipliers for an arbitrary number of vertices.
The upper cutoff can depend on the edge. Long edges use a constant lower
bound for the tilted cost and a lower bound on squared radius. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1400000

structure EdgeWindow where
  base : ℤ
  square : ℤ
  upper : ℤ

def EdgeWindow.contains (w : EdgeWindow) (r : ℝ) :=
  if w.upper = 0 then (w.base:ℝ)/100000 ≤ tilted (3/10) r ∧ (w.square:ℝ)/100000 ≤ r^2
  else r ≤ fp w.upper

noncomputable def EdgeWindow.ok (w : EdgeWindow) (c : ℤ) : Bool :=
  if w.upper = 0 then decide (0 ≤ c) else lineValid (10000*c) w.upper

noncomputable def EdgeWindow.score (w : EdgeWindow) (c : ℤ) : ℤ :=
  if w.upper = 0 then w.base*gramDen + w.square*c else lineValue (10000*c) w.upper

theorem EdgeWindow.lower (w : EdgeWindow) {c : ℤ} (ok : w.ok c = true)
    {r : ℝ} (hc : fineBox.covered fineCheck) (hr : 0 ≤ r) (hw : w.contains r) :
    (w.score c:ℝ) ≤ 100000*(gramDen:ℝ)*tilted (3/10) r + 100000*((c:ℝ)*r^2) := by
  unfold EdgeWindow.ok at ok
  unfold EdgeWindow.contains at hw
  unfold EdgeWindow.score
  split <;> rename_i he
  · simp only [he,ite_true] at ok hw
    have h : (0:ℝ) ≤ c := by exact_mod_cast (of_decide_eq_true ok : 0 ≤ c)
    push_cast
    unfold gramDen
    push_cast
    linarith only [hw.1,mul_le_mul_of_nonneg_left hw.2 h]
  · simp only [he,ite_false] at ok hw
    have ht := line_bound ok hc hr hw
    push_cast at ht
    linarith only [ht]

variable {N : ℕ}
structure Envelope (N : ℕ) where
  mask : ℕ
  vectors : Family N

noncomputable def Envelope.value (g : Envelope N) (window : EdgePair N → EdgeWindow) :=
  ∑ e ∈ unorderedPairs N, (window e).score (crossTerm g.vectors e)

noncomputable def Envelope.check (g : Envelope N) (window : EdgePair N → EdgeWindow) (b : ℚ) : Bool :=
  balanced g.vectors &&
    decide (∀ e ∈ unorderedPairs N, (window e).ok (crossTerm g.vectors e) = true) &&
    decide (100000*(gramDen:ℚ)*b < g.value window)

theorem tilted_sum {X : Config 3 N} (hf : CollisionFree X)
    (hs : Stationary (morseEnergy 3 3 N) X) :
    (∑ e ∈ unorderedPairs N, tilted (3/10) (morseDistance X e.1 e.2)) = morseEnergy 3 3 N X := by
  unfold tilted
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, morse_stationary_virial_zero
    (by norm_num : (0:ℝ) < 3) X hf hs, mul_zero, sub_zero]
  rfl

theorem Envelope.sound (g : Envelope N) (window : EdgePair N → EdgeWindow) {b : ℚ}
    (ok : g.check window b = true) (hc : fineBox.covered fineCheck)
    (X : Config 3 N) (hf : CollisionFree X) (hs : Stationary (morseEnergy 3 3 N) X)
    (hw : ∀ e ∈ unorderedPairs N, (window e).contains (morseDistance X e.1 e.2)) :
    (b:ℝ) < morseEnergy 3 3 N X := by
  obtain ⟨h,hv⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hz,he⟩ := Bool.and_eq_true_iff.mp h
  have hh := Finset.sum_le_sum fun e (ho : e ∈ unorderedPairs N) =>
    (window e).lower (r := morseDistance X e.1 e.2) (of_decide_eq_true he e ho) hc (Real.sqrt_nonneg _) (hw e ho)
  simp only [dist_sq] at hh
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Int.cast_sum] at hh
  have hi := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true hv)
  change (g.value window:ℝ) ≤ _ at hh
  push_cast at hi
  apply lt_of_mul_lt_mul_left _ (by norm_num [gramDen] : (0:ℝ) ≤ 100000*gramDen)
  rw [← tilted_sum hf hs]
  linarith only [hi,hh,cross_nonpos X g.vectors hz]

end Morse8
