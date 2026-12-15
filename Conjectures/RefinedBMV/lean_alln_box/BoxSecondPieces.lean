import BoxStageData

namespace RefinedBMV.AllNCubic.Interior

def boxSecondSlice (sq h : Array Int) (k start size : Nat) : Int :=
  ((List.range size).map fun j =>
    let v:=h[k-(start+j)]?.getD 0
    if v=0 then 0 else (sq[start+j]?.getD 0)*v).sum

end RefinedBMV.AllNCubic.Interior
