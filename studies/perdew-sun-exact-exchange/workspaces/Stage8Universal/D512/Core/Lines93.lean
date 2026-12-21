import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line465 : Int := lineData 465
theorem line465_eq : gramLine 1344 465 packedB = line465 := by decide +kernel
def line466 : Int := lineData 466
theorem line466_eq : gramLine 1344 466 packedB = line466 := by decide +kernel
def line467 : Int := lineData 467
theorem line467_eq : gramLine 1344 467 packedB = line467 := by decide +kernel
def line468 : Int := lineData 468
theorem line468_eq : gramLine 1344 468 packedB = line468 := by decide +kernel
def line469 : Int := lineData 469
theorem line469_eq : gramLine 1344 469 packedB = line469 := by decide +kernel
def linesBlock93 : List Int := [line465, line466, line467, line468, line469]
theorem linesBlock93_eq : ((List.range 5).map fun i => gramLine 1344 (465+i) packedB) = linesBlock93 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock93, line465_eq, line466_eq, line467_eq, line468_eq, line469_eq]
end Stage8Universal.D512
