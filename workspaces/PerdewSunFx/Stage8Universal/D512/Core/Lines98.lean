import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line490 : Int := lineData 490
theorem line490_eq : gramLine 1344 490 packedB = line490 := by decide +kernel
def line491 : Int := lineData 491
theorem line491_eq : gramLine 1344 491 packedB = line491 := by decide +kernel
def line492 : Int := lineData 492
theorem line492_eq : gramLine 1344 492 packedB = line492 := by decide +kernel
def line493 : Int := lineData 493
theorem line493_eq : gramLine 1344 493 packedB = line493 := by decide +kernel
def line494 : Int := lineData 494
theorem line494_eq : gramLine 1344 494 packedB = line494 := by decide +kernel
def linesBlock98 : List Int := [line490, line491, line492, line493, line494]
theorem linesBlock98_eq : ((List.range 5).map fun i => gramLine 1344 (490+i) packedB) = linesBlock98 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock98, line490_eq, line491_eq, line492_eq, line493_eq, line494_eq]
end Stage8Universal.D512
