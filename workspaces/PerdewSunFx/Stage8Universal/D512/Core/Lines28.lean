import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line140 : Int := lineData 140
theorem line140_eq : gramLine 1344 140 packedB = line140 := by decide +kernel
def line141 : Int := lineData 141
theorem line141_eq : gramLine 1344 141 packedB = line141 := by decide +kernel
def line142 : Int := lineData 142
theorem line142_eq : gramLine 1344 142 packedB = line142 := by decide +kernel
def line143 : Int := lineData 143
theorem line143_eq : gramLine 1344 143 packedB = line143 := by decide +kernel
def line144 : Int := lineData 144
theorem line144_eq : gramLine 1344 144 packedB = line144 := by decide +kernel
def linesBlock28 : List Int := [line140, line141, line142, line143, line144]
theorem linesBlock28_eq : ((List.range 5).map fun i => gramLine 1344 (140+i) packedB) = linesBlock28 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock28, line140_eq, line141_eq, line142_eq, line143_eq, line144_eq]
end Stage8Universal.D512
