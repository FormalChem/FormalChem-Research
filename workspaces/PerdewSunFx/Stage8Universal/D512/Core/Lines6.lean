import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line30 : Int := lineData 30
theorem line30_eq : gramLine 1344 30 packedB = line30 := by decide +kernel
def line31 : Int := lineData 31
theorem line31_eq : gramLine 1344 31 packedB = line31 := by decide +kernel
def line32 : Int := lineData 32
theorem line32_eq : gramLine 1344 32 packedB = line32 := by decide +kernel
def line33 : Int := lineData 33
theorem line33_eq : gramLine 1344 33 packedB = line33 := by decide +kernel
def line34 : Int := lineData 34
theorem line34_eq : gramLine 1344 34 packedB = line34 := by decide +kernel
def linesBlock6 : List Int := [line30, line31, line32, line33, line34]
theorem linesBlock6_eq : ((List.range 5).map fun i => gramLine 1344 (30+i) packedB) = linesBlock6 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock6, line30_eq, line31_eq, line32_eq, line33_eq, line34_eq]
end Stage8Universal.D512
