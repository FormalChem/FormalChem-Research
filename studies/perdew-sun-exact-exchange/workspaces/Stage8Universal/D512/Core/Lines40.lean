import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line200 : Int := lineData 200
theorem line200_eq : gramLine 1344 200 packedB = line200 := by decide +kernel
def line201 : Int := lineData 201
theorem line201_eq : gramLine 1344 201 packedB = line201 := by decide +kernel
def line202 : Int := lineData 202
theorem line202_eq : gramLine 1344 202 packedB = line202 := by decide +kernel
def line203 : Int := lineData 203
theorem line203_eq : gramLine 1344 203 packedB = line203 := by decide +kernel
def line204 : Int := lineData 204
theorem line204_eq : gramLine 1344 204 packedB = line204 := by decide +kernel
def linesBlock40 : List Int := [line200, line201, line202, line203, line204]
theorem linesBlock40_eq : ((List.range 5).map fun i => gramLine 1344 (200+i) packedB) = linesBlock40 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock40, line200_eq, line201_eq, line202_eq, line203_eq, line204_eq]
end Stage8Universal.D512
