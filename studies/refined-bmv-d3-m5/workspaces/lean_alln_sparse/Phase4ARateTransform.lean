import Phase4ASpanRecord
import Phase4ALowOrders

namespace RefinedBMV.AllNCubic.Interior.LowOrders

def degreeAtInfinity (w : Nat) :=
  phase4aWordDigit w 4 + phase4aWordDigit w 5 - phase4aWordDigit w 6 - 6

def infinityShape (w : Nat) : Bool :=
  let d := phase4aWordDigit w
  decide (d 6 + 6 ≤ d 4 + d 5 ∧ d 4 + d 5 ≤ d 6 + 21)

/-- Kronecker base for the two geometric steps after clearing epsilon.
Their degrees are respectively at most 34 and 19. -/
def geometricBase : Int := 2^80

def transformAt (w : Nat) : Int :=
  let d := phase4aWordDigit w
  Phase4A.shift (phase4aWordCoefficient w*(1-geometricBase)^(d 4)*(1-geometricBase^35)^(d 5))
    (80*(d 2+35*d 3))

def transformedSource (s n h : Nat) : Int :=
  ((phase4aSpanWords s n).map fun w => if degreeAtInfinity w=h then transformAt w else 0).sum

def transformedTarget (cs : List Cell) (h : Nat) : Int :=
  (cs.map fun c => Phase4A.shift (c.coefficients[h]?.getD 0)
    (80*(c.beta.offset.natAbs/3+35*(c.gap.offset.natAbs/3)))).sum

def Cell.rateShape (m r : Nat) (c : Cell) : Bool := decide (
  c.beta.slope = 60 - (m:ℤ) ∧ c.gap.slope = 12 - (r:ℤ) ∧
  c.beta.offset = -3*(c.beta.offset.natAbs/3:Nat) ∧
  c.gap.offset = -3*(c.gap.offset.natAbs/3:Nat) ∧ c.beta.offset.natAbs/3 < 35 ∧ c.coefficients.length ≤ 16)

end RefinedBMV.AllNCubic.Interior.LowOrders
