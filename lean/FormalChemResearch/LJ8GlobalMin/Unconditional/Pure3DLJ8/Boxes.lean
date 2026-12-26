module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Gram
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.TreeReplay

@[expose] public section
set_option warningAsError false

/-! Outward-rounded root boxes, in units of 10⁻⁸ in squared distance. -/

open LJ8SoundnessKernel LJ8SparseGraphExclusion
namespace Pure3DLJ8.Replay
noncomputable section

def lo (weak : Bool) : ℤ := if weak then 195430577 else 81234169
def hi (weak : Bool) : ℤ := if weak then 616379929 else 195430578

theorem root_box {X : Config 8} {m : ℕ} (hf : CollisionFree X) (hs : Stationary X)
    (he : ljEnergy X ≤ U8) (hm : HasMask X m) (i j : Fin 8) (hne : i ≠ j) :
    Range (lo (m.testBit (edgeIndex i j))) (hi (m.testBit (edgeIndex i j))) (sqDist X i j) := by
  have hd := lj8_stationary_rmin_9013 X hf hs he i j hne
  have hu := lj8_sublevel_diameter_bound X hf he i j
  have iff0 := hm i j hne
  cases h : m.testBit (edgeIndex i j) with
  | false =>
    have ht := strong_bound (show ¬ Weak X i j by simp [iff0,h])
    norm_num [strongHi] at ht
    norm_num [Range,lo,hi]
    constructor <;> linarith
  | true =>
    have ht := weak_bound (iff0.mpr h) hd.le
    norm_num [weakLo] at ht
    norm_num [Range,lo,hi]
    constructor <;> linarith

theorem narrow_hi {a b : ℤ} {q : ℝ} (h : Range a b q) {t : ℚ} (e : q ≤ (t:ℝ)) (r : ℤ)
    (htr : 100000000*t ≤ r) : Range a r q := by
  have ht : 100000000*(t:ℝ) ≤ (r:ℝ) := by exact_mod_cast htr
  exact ⟨h.1,by linarith⟩

theorem narrow_lo {a b : ℤ} {q : ℝ} (h : Range a b q) {t : ℚ} (e : (t:ℝ) ≤ q) (r : ℤ)
    (htr : (r:ℚ) ≤ 100000000*t) : Range r b q := by
  have ht : (r:ℝ) ≤ 100000000*(t:ℝ) := by exact_mod_cast htr
  exact ⟨by linarith,h.2⟩

end
end Pure3DLJ8.Replay
