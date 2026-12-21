import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line340 : Int := lineData 340
theorem line340_eq : gramLine 1344 340 packedB = line340 := by decide +kernel
def line341 : Int := lineData 341
theorem line341_eq : gramLine 1344 341 packedB = line341 := by decide +kernel
def line342 : Int := lineData 342
theorem line342_eq : gramLine 1344 342 packedB = line342 := by decide +kernel
def line343 : Int := lineData 343
theorem line343_eq : gramLine 1344 343 packedB = line343 := by decide +kernel
def line344 : Int := lineData 344
theorem line344_eq : gramLine 1344 344 packedB = line344 := by decide +kernel
def linesBlock68 : List Int := [line340, line341, line342, line343, line344]
theorem linesBlock68_eq : ((List.range 5).map fun i => gramLine 1344 (340+i) packedB) = linesBlock68 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock68, line340_eq, line341_eq, line342_eq, line343_eq, line344_eq]
end Stage8Universal.D512
