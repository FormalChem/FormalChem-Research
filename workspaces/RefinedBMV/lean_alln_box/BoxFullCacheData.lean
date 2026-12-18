import BoxIndexedFactors
import BoxFastAxisData

namespace RefinedBMV.AllNCubic.Interior
open Finset

def BoxQLabel.whole (a : BoxQLabel) (cap k : ℕ) (b : ℤ) :=
  boxFullAxisWord a.thirds b cap k a.degree a.step

def BoxQLabel.wholeQ (a : BoxQLabel) (cap stride : ℕ) (b : ℤ) :=
  ∑ l ∈ range (cap+1), a.whole cap l b*b^(stride*l)

def BoxQLabel.wholeNorm (a : BoxQLabel) (cap : ℕ) :=
  ∑ l ∈ range (cap+1), a.whole cap l (-1)

structure BoxCompleteBetaCache (cap : ℕ) (b : ℤ) where
  label : BoxQLabel
  rate_nonneg : 0≤label.thirds
  packed : Array ℤ
  masses : Array ℤ
  correct : ∀ i : Fin (cap+1), label.whole cap i.val b = packed[i.val]?.getD 0 ∧
    label.whole cap i.val (-1) = masses[i.val]?.getD 0

structure BoxCompleteQCache (cap stride : ℕ) (b : ℤ) where
  label : BoxQLabel
  rate_nonneg : 0≤label.thirds
  packed : ℤ
  mass : ℤ
  correct : label.wholeQ cap stride b = packed ∧ label.wholeNorm cap = mass

end RefinedBMV.AllNCubic.Interior
