import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line110 : Int := lineData 110
theorem line110_eq : gramLine 1344 110 packedB = line110 := by decide +kernel
def line111 : Int := lineData 111
theorem line111_eq : gramLine 1344 111 packedB = line111 := by decide +kernel
def line112 : Int := lineData 112
theorem line112_eq : gramLine 1344 112 packedB = line112 := by decide +kernel
def line113 : Int := lineData 113
theorem line113_eq : gramLine 1344 113 packedB = line113 := by decide +kernel
def line114 : Int := lineData 114
theorem line114_eq : gramLine 1344 114 packedB = line114 := by decide +kernel
def linesBlock22 : List Int := [line110, line111, line112, line113, line114]
theorem linesBlock22_eq : ((List.range 5).map fun i => gramLine 1344 (110+i) packedB) = linesBlock22 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock22, line110_eq, line111_eq, line112_eq, line113_eq, line114_eq]
end Stage8Universal.D512
