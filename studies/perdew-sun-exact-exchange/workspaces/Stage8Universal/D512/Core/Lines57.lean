import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line285 : Int := lineData 285
theorem line285_eq : gramLine 1344 285 packedB = line285 := by decide +kernel
def line286 : Int := lineData 286
theorem line286_eq : gramLine 1344 286 packedB = line286 := by decide +kernel
def line287 : Int := lineData 287
theorem line287_eq : gramLine 1344 287 packedB = line287 := by decide +kernel
def line288 : Int := lineData 288
theorem line288_eq : gramLine 1344 288 packedB = line288 := by decide +kernel
def line289 : Int := lineData 289
theorem line289_eq : gramLine 1344 289 packedB = line289 := by decide +kernel
def linesBlock57 : List Int := [line285, line286, line287, line288, line289]
theorem linesBlock57_eq : ((List.range 5).map fun i => gramLine 1344 (285+i) packedB) = linesBlock57 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock57, line285_eq, line286_eq, line287_eq, line288_eq, line289_eq]
end Stage8Universal.D512
