import BoxSeedRows

namespace RefinedBMV.AllNCubic.Interior
open Finset

def BoxAtom.bLabel (a : BoxAtom) : BoxQLabel := ⟨a.betaThirds,a.betaStep,a.betaDegree⟩

def BoxQLabel.jet (a : BoxQLabel) (kb k d : ℕ) (b : ℤ) :=
  boxAxisPack b d (boxAxisInt a.thirds kb k a.degree a.step)

def BoxQLabel.mass (a : BoxQLabel) (kb k d : ℕ) :=
  boxAxisMass d (boxAxisInt a.thirds kb k a.degree a.step)

def BoxQLabel.qJet (a : BoxQLabel) (lb d stride : ℕ) (b : ℤ) :=
  ∑ l ∈ range (lb+1), a.jet lb l d b * b^(stride*l)

def BoxQLabel.qMass (a : BoxQLabel) (lb d : ℕ) :=
  ∑ l ∈ range (lb+1), a.mass lb l d

/-- Evaluate with shared beta- and q-axis tables. Each table is certified
on the labels that occur in the physical factor. -/
def boxCachedPack (s : List BoxAtom) (b : ℤ) (β q : BoxQLabel → ℤ) :=
  boxGroupedSum s BoxAtom.qLabel
    (fun a => a.weight*b^a.epsDegree*β a.bLabel) q

def boxCachedMass (s : List BoxAtom) (β q : BoxQLabel → ℤ) :=
  boxGroupedSum s BoxAtom.qLabel (fun a => |a.weight| * β a.bLabel) q

theorem box_cache_packed (s : List BoxAtom) (b : ℤ) (stride kb lb k d : ℕ)
    (beta q : BoxQLabel → ℤ)
    (hb : ∀ a ∈ s, beta a.bLabel = a.bLabel.jet kb k d b)
    (hq : ∀ a ∈ s, q a.qLabel = a.qLabel.qJet lb d stride b) :
    boxCachedPack s b beta q = boxEvalRaw s b stride kb lb k d := by
  rw [boxCachedPack,box_grouped_sum_eq,boxEvalRaw]
  exact congrArg List.sum (List.map_congr_left fun a ha => by rw [hb a ha,hq a ha]; rfl)

theorem box_cache_mass (s : List BoxAtom) (kb lb k d : ℕ)
    (beta q : BoxQLabel → ℤ)
    (hb : ∀ a ∈ s, beta a.bLabel = a.bLabel.mass kb k d)
    (hq : ∀ a ∈ s, q a.qLabel = a.qLabel.qMass lb d) :
    boxCachedMass s beta q = boxBoundRaw s kb lb k d := by
  rw [boxCachedMass,box_grouped_sum_eq,boxBoundRaw]
  exact congrArg List.sum (List.map_congr_left fun a ha => by rw [hb a ha,hq a ha]; rfl)

end RefinedBMV.AllNCubic.Interior
