module

public import FormalChemResearch.Morse8GlobalMin.Full.OrbitRoot

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition

theorem Localized.of_relabel {X Y : Shape} {d : ℝ} {p : Perm}
    (h : Localized (relabel p X) Y d) : Localized X Y d := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q.trans p,hq⟩

/-- A branch only has to refute physical configurations outside the ball. -/
def Outside (m : ℕ) (Y : Shape) (d : ℝ) (X : Shape) :=
  Physical m X ∧ ¬ Localized X Y d

theorem outside_stable (m : ℕ) (Y : Shape) (d : ℝ) : Stable m (Outside m Y d) :=
  fun p hp X h => ⟨stable8 m p hp X h.1,fun hl => h.2 hl.of_relabel⟩

theorem Refutes.outside {m : ℕ} {Y : Shape} {d : ℝ} {b : Intervals 8}
    (h : Refutes (Physical m) b) : Refutes (Outside m Y d) b :=
  fun X hx => h X hx.1

/-- Exact rational upper bound on the sum of squared errors in squared distances.
The permutation maps reference labels to labels of the cell. -/
def boxError (b : Intervals 8) (c : Centre) (p : Fin 8 → Fin 8) : ℚ :=
  ∑ e ∈ unorderedPairs 8,
    let a := b (rename p e)
    let q := ∑ k, (c e.1 k - c e.2 k)^2
    (max (((a.hi:ℚ)/unitZ)^2 - q) (q - (max 0 ((a.lo:ℚ)/unitZ))^2))^2

theorem boxError_sound {b : Intervals 8} {X : Shape} (hb : InCell X b)
    (c : Centre) (p : Perm) :
    distanceError (relabel p X) (reference c) ≤ (boxError b c p : ℝ) := by
  unfold distanceError boxError
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro e he
  have hd : morseDistance (relabel p X) e.1 e.2 =
      morseDistance X (rename p e).1 (rename p e).2 := by
    change morseDistance X (p e.1) (p e.2) = _
    rcases le_total (p e.1) (p e.2) with h|h
    · simp [rename,min_eq_left h,max_eq_right h]
    · simp only [rename,min_eq_right h,max_eq_left h]
      exact dist_eq _ _ _
  have ha := hb _ (rename_mem p he)
  rw [← hd] at ha
  have hn : 0 ≤ morseDistance (relabel p X) e.1 e.2 := Real.sqrt_nonneg _
  have hl := pow_le_pow_left₀ (le_max_left _ _) (max_le hn ha.1) 2
  have hu := pow_le_pow_left₀ hn ha.2 2
  have hs := dist_sq (relabel p X) e.1 e.2
  have hlo := hl.trans hs.le
  have hhi := hs.ge.trans hu
  have hc : sqDist (reference c) e.1 e.2 =
      ↑(∑ k, (c e.1 k - c e.2 k)^2) := by
    simp [sqDist,reference]
  rw [hc]
  push_cast
  apply sq_le_sq.mpr
  apply le_trans _ (le_abs_self _)
  apply abs_sub_le_iff.mpr
  exact ⟨(sub_le_sub_right hhi _).trans (le_max_left _ _),
    (sub_le_sub_left hlo _).trans (le_max_right _ _)⟩

def localizedBox (b : Intervals 8) (c : Centre) (d : ℚ) (a z : ℕ) : Bool :=
  let p := vertex (N := 8) a
  let q := vertex (N := 8) z
  decide ((∀ i, p (q i) = i ∧ q (p i) = i) ∧ boxError b c p ≤ d)

theorem localizedBox_sound {b : Intervals 8} {c : Centre} {d : ℚ} {a z : ℕ}
    (ok : localizedBox b c d a z = true) {X : Shape} (hb : InCell X b) :
    Localized X (reference c) d := by
  obtain ⟨hi,he⟩ := of_decide_eq_true ok
  let p : Perm := ⟨vertex a,vertex z,fun i => (hi i).2,fun i => (hi i).1⟩
  exact ⟨p,(boxError_sound hb c p).trans (Rat.cast_le.mpr he)⟩

end Morse8
