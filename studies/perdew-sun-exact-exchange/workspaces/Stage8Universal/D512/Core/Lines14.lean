import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line70 : Int := lineData 70
theorem line70_eq : gramLine 1344 70 packedB = line70 := by decide +kernel
def line71 : Int := lineData 71
theorem line71_eq : gramLine 1344 71 packedB = line71 := by decide +kernel
def line72 : Int := lineData 72
theorem line72_eq : gramLine 1344 72 packedB = line72 := by decide +kernel
def line73 : Int := lineData 73
theorem line73_eq : gramLine 1344 73 packedB = line73 := by decide +kernel
def line74 : Int := lineData 74
theorem line74_eq : gramLine 1344 74 packedB = line74 := by decide +kernel
def linesBlock14 : List Int := [line70, line71, line72, line73, line74]
theorem linesBlock14_eq : ((List.range 5).map fun i => gramLine 1344 (70+i) packedB) = linesBlock14 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock14, line70_eq, line71_eq, line72_eq, line73_eq, line74_eq]
end Stage8Universal.D512
