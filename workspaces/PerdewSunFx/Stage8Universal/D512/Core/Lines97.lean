import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line485 : Int := lineData 485
theorem line485_eq : gramLine 1344 485 packedB = line485 := by decide +kernel
def line486 : Int := lineData 486
theorem line486_eq : gramLine 1344 486 packedB = line486 := by decide +kernel
def line487 : Int := lineData 487
theorem line487_eq : gramLine 1344 487 packedB = line487 := by decide +kernel
def line488 : Int := lineData 488
theorem line488_eq : gramLine 1344 488 packedB = line488 := by decide +kernel
def line489 : Int := lineData 489
theorem line489_eq : gramLine 1344 489 packedB = line489 := by decide +kernel
def linesBlock97 : List Int := [line485, line486, line487, line488, line489]
theorem linesBlock97_eq : ((List.range 5).map fun i => gramLine 1344 (485+i) packedB) = linesBlock97 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock97, line485_eq, line486_eq, line487_eq, line488_eq, line489_eq]
end Stage8Universal.D512
