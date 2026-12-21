import Stage8Universal.D512.Core.AssembleGram
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def colL1 (v : Int) : Nat :=
  (List.range 514).foldl (fun a j => a + (decode v j).natAbs) 0
end Stage8Universal.D512
