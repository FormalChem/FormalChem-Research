import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line265 : Int := lineData 265
theorem line265_eq : gramLine 1344 265 packedB = line265 := by decide +kernel
def line266 : Int := lineData 266
theorem line266_eq : gramLine 1344 266 packedB = line266 := by decide +kernel
def line267 : Int := lineData 267
theorem line267_eq : gramLine 1344 267 packedB = line267 := by decide +kernel
def line268 : Int := lineData 268
theorem line268_eq : gramLine 1344 268 packedB = line268 := by decide +kernel
def line269 : Int := lineData 269
theorem line269_eq : gramLine 1344 269 packedB = line269 := by decide +kernel
def linesBlock53 : List Int := [line265, line266, line267, line268, line269]
theorem linesBlock53_eq : ((List.range 5).map fun i => gramLine 1344 (265+i) packedB) = linesBlock53 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock53, line265_eq, line266_eq, line267_eq, line268_eq, line269_eq]
end Stage8Universal.D512
