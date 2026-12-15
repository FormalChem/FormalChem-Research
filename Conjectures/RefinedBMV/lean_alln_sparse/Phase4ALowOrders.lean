namespace RefinedBMV.AllNCubic.Interior.LowOrders

/-- Reciprocal epsilon is the polynomial variable. Its large integer value is
used exclusively for exact bounded-digit checks. -/
def radix : Int := 2^384

structure Rate where
  slope : Int
  offset : Int
  deriving DecidableEq, Inhabited

def Rate.atInt (r : Rate) (x : Int) := r.slope*x + r.offset

structure Cell where
  beta : Rate
  gap : Rate
  coefficients : List Int
  digits : Int
  deriving DecidableEq, Inhabited

def horner (x : Int) (cs : List Int) := cs.foldr (fun c rest => c+x*rest) 0

def Cell.valid (c : Cell) := decide (c.digits = horner radix c.coefficients ∧
  c.beta.slope.natAbs+c.beta.offset.natAbs ≤ 256 ∧ c.gap.slope.natAbs+c.gap.offset.natAbs ≤ 256)

def Cell.mass (c : Cell) := (c.coefficients.map Int.natAbs).sum

def betaMoment (cells : List Cell) (k : Nat) : Int :=
  (cells.map fun c => c.digits*(c.beta.atInt radix)^k).sum

def gapMoment (cells : List Cell) (l : Nat) : Int :=
  (cells.map fun c => c.digits*(c.gap.atInt radix)^l).sum

def twoMoment (cells : List Cell) (k l : Nat) : Int :=
  (cells.map fun c => c.digits*(c.beta.atInt radix)^k*(c.gap.atInt radix)^l).sum

end RefinedBMV.AllNCubic.Interior.LowOrders
