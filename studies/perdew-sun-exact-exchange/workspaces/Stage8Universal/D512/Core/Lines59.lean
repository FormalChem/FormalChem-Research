import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line295 : Int := lineData 295
theorem line295_eq : gramLine 1344 295 packedB = line295 := by decide +kernel
def line296 : Int := lineData 296
theorem line296_eq : gramLine 1344 296 packedB = line296 := by decide +kernel
def line297 : Int := lineData 297
theorem line297_eq : gramLine 1344 297 packedB = line297 := by decide +kernel
def line298 : Int := lineData 298
theorem line298_eq : gramLine 1344 298 packedB = line298 := by decide +kernel
def line299 : Int := lineData 299
theorem line299_eq : gramLine 1344 299 packedB = line299 := by decide +kernel
def linesBlock59 : List Int := [line295, line296, line297, line298, line299]
theorem linesBlock59_eq : ((List.range 5).map fun i => gramLine 1344 (295+i) packedB) = linesBlock59 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock59, line295_eq, line296_eq, line297_eq, line298_eq, line299_eq]
end Stage8Universal.D512
