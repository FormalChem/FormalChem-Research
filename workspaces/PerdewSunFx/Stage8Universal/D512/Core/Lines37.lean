import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line185 : Int := lineData 185
theorem line185_eq : gramLine 1344 185 packedB = line185 := by decide +kernel
def line186 : Int := lineData 186
theorem line186_eq : gramLine 1344 186 packedB = line186 := by decide +kernel
def line187 : Int := lineData 187
theorem line187_eq : gramLine 1344 187 packedB = line187 := by decide +kernel
def line188 : Int := lineData 188
theorem line188_eq : gramLine 1344 188 packedB = line188 := by decide +kernel
def line189 : Int := lineData 189
theorem line189_eq : gramLine 1344 189 packedB = line189 := by decide +kernel
def linesBlock37 : List Int := [line185, line186, line187, line188, line189]
theorem linesBlock37_eq : ((List.range 5).map fun i => gramLine 1344 (185+i) packedB) = linesBlock37 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock37, line185_eq, line186_eq, line187_eq, line188_eq, line189_eq]
end Stage8Universal.D512
