import BoxStageData
import BoxKernelData

namespace RefinedBMV.AllNCubic.Interior

def boxStageF1 (m : Int) (gs h ps q : Array Int) (k : Nat) (signed : Bool) : Int :=
  let a := boxSecondRow m gs h k
  let b := boxSecondRow m ps q k
  if signed then a-b else a+b

def boxStageBlock (w slots l stride d : Nat) (v : Int) : Int :=
  ((v+boxLaneBias w slots)/((1 <<< (w*(stride*l)):Nat):Int))%((1 <<< (w*(d+1)):Nat):Int)

def boxStagePrefixSum (w slots l stride d : Nat) (v : Int) : Int :=
  let b : Int := (1 <<< w:Nat)
  let col := boxStageBlock w slots l stride d v
  ((List.range (d+1)).map fun j => (col/((1 <<< (w*j):Nat):Int))%b-b/2).sum

end RefinedBMV.AllNCubic.Interior
