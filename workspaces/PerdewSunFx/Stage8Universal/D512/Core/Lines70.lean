import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line350 : Int := lineData 350
theorem line350_eq : gramLine 1344 350 packedB = line350 := by decide +kernel
def line351 : Int := lineData 351
theorem line351_eq : gramLine 1344 351 packedB = line351 := by decide +kernel
def line352 : Int := lineData 352
theorem line352_eq : gramLine 1344 352 packedB = line352 := by decide +kernel
def line353 : Int := lineData 353
theorem line353_eq : gramLine 1344 353 packedB = line353 := by decide +kernel
def line354 : Int := lineData 354
theorem line354_eq : gramLine 1344 354 packedB = line354 := by decide +kernel
def linesBlock70 : List Int := [line350, line351, line352, line353, line354]
theorem linesBlock70_eq : ((List.range 5).map fun i => gramLine 1344 (350+i) packedB) = linesBlock70 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock70, line350_eq, line351_eq, line352_eq, line353_eq, line354_eq]
end Stage8Universal.D512
