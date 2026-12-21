import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line35 : Int := lineData 35
theorem line35_eq : gramLine 1344 35 packedB = line35 := by decide +kernel
def line36 : Int := lineData 36
theorem line36_eq : gramLine 1344 36 packedB = line36 := by decide +kernel
def line37 : Int := lineData 37
theorem line37_eq : gramLine 1344 37 packedB = line37 := by decide +kernel
def line38 : Int := lineData 38
theorem line38_eq : gramLine 1344 38 packedB = line38 := by decide +kernel
def line39 : Int := lineData 39
theorem line39_eq : gramLine 1344 39 packedB = line39 := by decide +kernel
def linesBlock7 : List Int := [line35, line36, line37, line38, line39]
theorem linesBlock7_eq : ((List.range 5).map fun i => gramLine 1344 (35+i) packedB) = linesBlock7 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock7, line35_eq, line36_eq, line37_eq, line38_eq, line39_eq]
end Stage8Universal.D512
