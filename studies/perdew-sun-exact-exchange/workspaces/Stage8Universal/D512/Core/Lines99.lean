import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line495 : Int := lineData 495
theorem line495_eq : gramLine 1344 495 packedB = line495 := by decide +kernel
def line496 : Int := lineData 496
theorem line496_eq : gramLine 1344 496 packedB = line496 := by decide +kernel
def line497 : Int := lineData 497
theorem line497_eq : gramLine 1344 497 packedB = line497 := by decide +kernel
def line498 : Int := lineData 498
theorem line498_eq : gramLine 1344 498 packedB = line498 := by decide +kernel
def line499 : Int := lineData 499
theorem line499_eq : gramLine 1344 499 packedB = line499 := by decide +kernel
def linesBlock99 : List Int := [line495, line496, line497, line498, line499]
theorem linesBlock99_eq : ((List.range 5).map fun i => gramLine 1344 (495+i) packedB) = linesBlock99 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock99, line495_eq, line496_eq, line497_eq, line498_eq, line499_eq]
end Stage8Universal.D512
