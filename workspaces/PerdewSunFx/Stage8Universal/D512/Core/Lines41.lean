import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line205 : Int := lineData 205
theorem line205_eq : gramLine 1344 205 packedB = line205 := by decide +kernel
def line206 : Int := lineData 206
theorem line206_eq : gramLine 1344 206 packedB = line206 := by decide +kernel
def line207 : Int := lineData 207
theorem line207_eq : gramLine 1344 207 packedB = line207 := by decide +kernel
def line208 : Int := lineData 208
theorem line208_eq : gramLine 1344 208 packedB = line208 := by decide +kernel
def line209 : Int := lineData 209
theorem line209_eq : gramLine 1344 209 packedB = line209 := by decide +kernel
def linesBlock41 : List Int := [line205, line206, line207, line208, line209]
theorem linesBlock41_eq : ((List.range 5).map fun i => gramLine 1344 (205+i) packedB) = linesBlock41 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock41, line205_eq, line206_eq, line207_eq, line208_eq, line209_eq]
end Stage8Universal.D512
