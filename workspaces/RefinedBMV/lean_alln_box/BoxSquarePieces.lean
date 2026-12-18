import BoxStageData

namespace RefinedBMV.AllNCubic.Interior

def boxSquareSlice (m : Int) (a : Array Int) (k start size : Nat) : Int :=
  boxModSum m size fun j => (a[start+j]?.getD 0)*(a[k-(start+j)]?.getD 0)

def boxSquareDiagonal (a : Array Int) (k : Nat) : Int :=
  if k%2=0 then (a[k/2]?.getD 0)^2 else 0

end RefinedBMV.AllNCubic.Interior
