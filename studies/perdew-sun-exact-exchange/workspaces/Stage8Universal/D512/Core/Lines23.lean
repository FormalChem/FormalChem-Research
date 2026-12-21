import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line115 : Int := lineData 115
theorem line115_eq : gramLine 1344 115 packedB = line115 := by decide +kernel
def line116 : Int := lineData 116
theorem line116_eq : gramLine 1344 116 packedB = line116 := by decide +kernel
def line117 : Int := lineData 117
theorem line117_eq : gramLine 1344 117 packedB = line117 := by decide +kernel
def line118 : Int := lineData 118
theorem line118_eq : gramLine 1344 118 packedB = line118 := by decide +kernel
def line119 : Int := lineData 119
theorem line119_eq : gramLine 1344 119 packedB = line119 := by decide +kernel
def linesBlock23 : List Int := [line115, line116, line117, line118, line119]
theorem linesBlock23_eq : ((List.range 5).map fun i => gramLine 1344 (115+i) packedB) = linesBlock23 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock23, line115_eq, line116_eq, line117_eq, line118_eq, line119_eq]
end Stage8Universal.D512
