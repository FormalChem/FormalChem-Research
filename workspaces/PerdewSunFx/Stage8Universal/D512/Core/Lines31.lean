import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line155 : Int := lineData 155
theorem line155_eq : gramLine 1344 155 packedB = line155 := by decide +kernel
def line156 : Int := lineData 156
theorem line156_eq : gramLine 1344 156 packedB = line156 := by decide +kernel
def line157 : Int := lineData 157
theorem line157_eq : gramLine 1344 157 packedB = line157 := by decide +kernel
def line158 : Int := lineData 158
theorem line158_eq : gramLine 1344 158 packedB = line158 := by decide +kernel
def line159 : Int := lineData 159
theorem line159_eq : gramLine 1344 159 packedB = line159 := by decide +kernel
def linesBlock31 : List Int := [line155, line156, line157, line158, line159]
theorem linesBlock31_eq : ((List.range 5).map fun i => gramLine 1344 (155+i) packedB) = linesBlock31 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock31, line155_eq, line156_eq, line157_eq, line158_eq, line159_eq]
end Stage8Universal.D512
