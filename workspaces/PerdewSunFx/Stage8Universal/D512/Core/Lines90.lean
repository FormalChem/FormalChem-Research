import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line450 : Int := lineData 450
theorem line450_eq : gramLine 1344 450 packedB = line450 := by decide +kernel
def line451 : Int := lineData 451
theorem line451_eq : gramLine 1344 451 packedB = line451 := by decide +kernel
def line452 : Int := lineData 452
theorem line452_eq : gramLine 1344 452 packedB = line452 := by decide +kernel
def line453 : Int := lineData 453
theorem line453_eq : gramLine 1344 453 packedB = line453 := by decide +kernel
def line454 : Int := lineData 454
theorem line454_eq : gramLine 1344 454 packedB = line454 := by decide +kernel
def linesBlock90 : List Int := [line450, line451, line452, line453, line454]
theorem linesBlock90_eq : ((List.range 5).map fun i => gramLine 1344 (450+i) packedB) = linesBlock90 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock90, line450_eq, line451_eq, line452_eq, line453_eq, line454_eq]
end Stage8Universal.D512
