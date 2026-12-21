import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line290 : Int := lineData 290
theorem line290_eq : gramLine 1344 290 packedB = line290 := by decide +kernel
def line291 : Int := lineData 291
theorem line291_eq : gramLine 1344 291 packedB = line291 := by decide +kernel
def line292 : Int := lineData 292
theorem line292_eq : gramLine 1344 292 packedB = line292 := by decide +kernel
def line293 : Int := lineData 293
theorem line293_eq : gramLine 1344 293 packedB = line293 := by decide +kernel
def line294 : Int := lineData 294
theorem line294_eq : gramLine 1344 294 packedB = line294 := by decide +kernel
def linesBlock58 : List Int := [line290, line291, line292, line293, line294]
theorem linesBlock58_eq : ((List.range 5).map fun i => gramLine 1344 (290+i) packedB) = linesBlock58 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock58, line290_eq, line291_eq, line292_eq, line293_eq, line294_eq]
end Stage8Universal.D512
