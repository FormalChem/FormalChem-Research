import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line5 : Int := lineData 5
theorem line5_eq : gramLine 1344 5 packedB = line5 := by decide +kernel
def line6 : Int := lineData 6
theorem line6_eq : gramLine 1344 6 packedB = line6 := by decide +kernel
def line7 : Int := lineData 7
theorem line7_eq : gramLine 1344 7 packedB = line7 := by decide +kernel
def line8 : Int := lineData 8
theorem line8_eq : gramLine 1344 8 packedB = line8 := by decide +kernel
def line9 : Int := lineData 9
theorem line9_eq : gramLine 1344 9 packedB = line9 := by decide +kernel
def linesBlock1 : List Int := [line5, line6, line7, line8, line9]
theorem linesBlock1_eq : ((List.range 5).map fun i => gramLine 1344 (5+i) packedB) = linesBlock1 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock1, line5_eq, line6_eq, line7_eq, line8_eq, line9_eq]
end Stage8Universal.D512
