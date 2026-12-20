import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line475 : Int := lineData 475
theorem line475_eq : gramLine 1344 475 packedB = line475 := by decide +kernel
def line476 : Int := lineData 476
theorem line476_eq : gramLine 1344 476 packedB = line476 := by decide +kernel
def line477 : Int := lineData 477
theorem line477_eq : gramLine 1344 477 packedB = line477 := by decide +kernel
def line478 : Int := lineData 478
theorem line478_eq : gramLine 1344 478 packedB = line478 := by decide +kernel
def line479 : Int := lineData 479
theorem line479_eq : gramLine 1344 479 packedB = line479 := by decide +kernel
def linesBlock95 : List Int := [line475, line476, line477, line478, line479]
theorem linesBlock95_eq : ((List.range 5).map fun i => gramLine 1344 (475+i) packedB) = linesBlock95 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock95, line475_eq, line476_eq, line477_eq, line478_eq, line479_eq]
end Stage8Universal.D512
