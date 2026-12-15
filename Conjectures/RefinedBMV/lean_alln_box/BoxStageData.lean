import BoxRowLiteral

namespace RefinedBMV.AllNCubic.Interior

/-- The same checked square row can be used by every subsequent beta row in its tile. -/
def boxSquareRow (m : Int) (a : Array Int) (k : Nat) : Int :=
  boxModSum m (k+1) fun i => a[i]?.getD 0*a[k-i]?.getD 0

def boxSecondRow (m : Int) (sq h : Array Int) (k : Nat) : Int :=
  boxModSum m (k+1) fun i => sq[i]?.getD 0*h[k-i]?.getD 0

end RefinedBMV.AllNCubic.Interior
