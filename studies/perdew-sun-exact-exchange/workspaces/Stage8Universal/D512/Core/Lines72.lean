import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line360 : Int := lineData 360
theorem line360_eq : gramLine 1344 360 packedB = line360 := by decide +kernel
def line361 : Int := lineData 361
theorem line361_eq : gramLine 1344 361 packedB = line361 := by decide +kernel
def line362 : Int := lineData 362
theorem line362_eq : gramLine 1344 362 packedB = line362 := by decide +kernel
def line363 : Int := lineData 363
theorem line363_eq : gramLine 1344 363 packedB = line363 := by decide +kernel
def line364 : Int := lineData 364
theorem line364_eq : gramLine 1344 364 packedB = line364 := by decide +kernel
def linesBlock72 : List Int := [line360, line361, line362, line363, line364]
theorem linesBlock72_eq : ((List.range 5).map fun i => gramLine 1344 (360+i) packedB) = linesBlock72 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock72, line360_eq, line361_eq, line362_eq, line363_eq, line364_eq]
end Stage8Universal.D512
