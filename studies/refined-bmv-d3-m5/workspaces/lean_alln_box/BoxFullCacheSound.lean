import BoxFullCacheData
import BoxFastAxis

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem axis_full_mass (a : BoxQLabel) (ha : 0≤a.thirds) (cap k d : ℕ) (hk : k≤cap) (hd : cap≤d) :
    a.mass cap k d = a.whole cap k (-1) := by
  rw [BoxQLabel.whole,box_full_axis_word_eq _ _ _ _ _ _ d hk (hk.trans hd) (by norm_num)]
  simp only [BoxQLabel.mass,boxAxisMass,boxAxisPack,box_axis_integer_sign a.thirds ha cap k a.degree a.step _ hk]

def BoxCompleteBetaCache.toCache {cap b} (a : BoxCompleteBetaCache cap b) (d : ℕ) (hd : cap≤d) (hb : b≠0) :
    BoxBetaCache cap d b where
  label := a.label
  packed := a.packed
  masses := a.masses
  correct k := by
    have hk := Nat.le_of_lt_succ k.isLt
    exact ⟨(box_full_axis_word_eq _ _ _ _ _ _ d hk (hk.trans hd) hb).symm.trans (a.correct k).1,
      (axis_full_mass _ a.rate_nonneg _ _ _ hk hd).trans (a.correct k).2⟩

def BoxCompleteQCache.toCache {cap stride b} (a : BoxCompleteQCache cap stride b) (d : ℕ)
    (hd : cap≤d) (hb : b≠0) : BoxQCache cap d stride b where
  label := a.label
  packed := a.packed
  mass := a.mass
  correct := by
    constructor
    · apply Eq.trans _ a.correct.1
      apply sum_congr rfl; intro i hi
      have hk := Nat.le_of_lt_succ (mem_range.mp hi)
      exact congrArg (fun z => z*b^(stride*i)) (box_full_axis_word_eq _ _ _ _ _ _ d hk (hk.trans hd) hb).symm
    · apply Eq.trans _ a.correct.2
      apply sum_congr rfl; intro i hi
      exact axis_full_mass _ a.rate_nonneg _ _ _ (by simpa using hi) hd

end RefinedBMV.AllNCubic.Interior
