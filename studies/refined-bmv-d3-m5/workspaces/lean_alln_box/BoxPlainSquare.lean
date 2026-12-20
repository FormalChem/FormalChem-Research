import BoxSquarePieces

namespace RefinedBMV.AllNCubic.Interior

/-- All products in a slice have bounded degree. Their integer sum can be reduced once. -/
def boxPlainSquareSlice (a : Array Int) (k start size : Nat) : Int :=
  ((List.range size).map fun j => (a[start+j]?.getD 0)*(a[k-(start+j)]?.getD 0)).sum

end RefinedBMV.AllNCubic.Interior
