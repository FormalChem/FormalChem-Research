import BoxPrefixData

namespace RefinedBMV.AllNCubic.Interior

def boxPrefixSlice (m : Int) (sq other : Array Int) (k start size : Nat) : Int :=
  ((List.range size).map fun j =>
    boxPrefixProduct m (sq[start+j]?.getD 0) (other[k-(start+j)]?.getD 0)).sum

end RefinedBMV.AllNCubic.Interior
