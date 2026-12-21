import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line10 : Int := lineData 10
theorem line10_eq : gramLine 1344 10 packedB = line10 := by decide +kernel
def line11 : Int := lineData 11
theorem line11_eq : gramLine 1344 11 packedB = line11 := by decide +kernel
def line12 : Int := lineData 12
theorem line12_eq : gramLine 1344 12 packedB = line12 := by decide +kernel
def line13 : Int := lineData 13
theorem line13_eq : gramLine 1344 13 packedB = line13 := by decide +kernel
def line14 : Int := lineData 14
theorem line14_eq : gramLine 1344 14 packedB = line14 := by decide +kernel
def linesBlock2 : List Int := [line10, line11, line12, line13, line14]
theorem linesBlock2_eq : ((List.range 5).map fun i => gramLine 1344 (10+i) packedB) = linesBlock2 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock2, line10_eq, line11_eq, line12_eq, line13_eq, line14_eq]
end Stage8Universal.D512
