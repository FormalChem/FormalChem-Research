import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line480 : Int := lineData 480
theorem line480_eq : gramLine 1344 480 packedB = line480 := by decide +kernel
def line481 : Int := lineData 481
theorem line481_eq : gramLine 1344 481 packedB = line481 := by decide +kernel
def line482 : Int := lineData 482
theorem line482_eq : gramLine 1344 482 packedB = line482 := by decide +kernel
def line483 : Int := lineData 483
theorem line483_eq : gramLine 1344 483 packedB = line483 := by decide +kernel
def line484 : Int := lineData 484
theorem line484_eq : gramLine 1344 484 packedB = line484 := by decide +kernel
def linesBlock96 : List Int := [line480, line481, line482, line483, line484]
theorem linesBlock96_eq : ((List.range 5).map fun i => gramLine 1344 (480+i) packedB) = linesBlock96 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock96, line480_eq, line481_eq, line482_eq, line483_eq, line484_eq]
end Stage8Universal.D512
