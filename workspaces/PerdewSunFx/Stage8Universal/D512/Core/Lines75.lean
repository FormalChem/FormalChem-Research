import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line375 : Int := lineData 375
theorem line375_eq : gramLine 1344 375 packedB = line375 := by decide +kernel
def line376 : Int := lineData 376
theorem line376_eq : gramLine 1344 376 packedB = line376 := by decide +kernel
def line377 : Int := lineData 377
theorem line377_eq : gramLine 1344 377 packedB = line377 := by decide +kernel
def line378 : Int := lineData 378
theorem line378_eq : gramLine 1344 378 packedB = line378 := by decide +kernel
def line379 : Int := lineData 379
theorem line379_eq : gramLine 1344 379 packedB = line379 := by decide +kernel
def linesBlock75 : List Int := [line375, line376, line377, line378, line379]
theorem linesBlock75_eq : ((List.range 5).map fun i => gramLine 1344 (375+i) packedB) = linesBlock75 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock75, line375_eq, line376_eq, line377_eq, line378_eq, line379_eq]
end Stage8Universal.D512
