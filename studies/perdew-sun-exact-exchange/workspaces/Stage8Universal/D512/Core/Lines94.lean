import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line470 : Int := lineData 470
theorem line470_eq : gramLine 1344 470 packedB = line470 := by decide +kernel
def line471 : Int := lineData 471
theorem line471_eq : gramLine 1344 471 packedB = line471 := by decide +kernel
def line472 : Int := lineData 472
theorem line472_eq : gramLine 1344 472 packedB = line472 := by decide +kernel
def line473 : Int := lineData 473
theorem line473_eq : gramLine 1344 473 packedB = line473 := by decide +kernel
def line474 : Int := lineData 474
theorem line474_eq : gramLine 1344 474 packedB = line474 := by decide +kernel
def linesBlock94 : List Int := [line470, line471, line472, line473, line474]
theorem linesBlock94_eq : ((List.range 5).map fun i => gramLine 1344 (470+i) packedB) = linesBlock94 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock94, line470_eq, line471_eq, line472_eq, line473_eq, line474_eq]
end Stage8Universal.D512
