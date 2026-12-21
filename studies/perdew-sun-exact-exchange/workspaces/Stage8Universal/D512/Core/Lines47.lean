import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line235 : Int := lineData 235
theorem line235_eq : gramLine 1344 235 packedB = line235 := by decide +kernel
def line236 : Int := lineData 236
theorem line236_eq : gramLine 1344 236 packedB = line236 := by decide +kernel
def line237 : Int := lineData 237
theorem line237_eq : gramLine 1344 237 packedB = line237 := by decide +kernel
def line238 : Int := lineData 238
theorem line238_eq : gramLine 1344 238 packedB = line238 := by decide +kernel
def line239 : Int := lineData 239
theorem line239_eq : gramLine 1344 239 packedB = line239 := by decide +kernel
def linesBlock47 : List Int := [line235, line236, line237, line238, line239]
theorem linesBlock47_eq : ((List.range 5).map fun i => gramLine 1344 (235+i) packedB) = linesBlock47 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock47, line235_eq, line236_eq, line237_eq, line238_eq, line239_eq]
end Stage8Universal.D512
