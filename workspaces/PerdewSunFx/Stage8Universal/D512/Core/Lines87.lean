import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line435 : Int := lineData 435
theorem line435_eq : gramLine 1344 435 packedB = line435 := by decide +kernel
def line436 : Int := lineData 436
theorem line436_eq : gramLine 1344 436 packedB = line436 := by decide +kernel
def line437 : Int := lineData 437
theorem line437_eq : gramLine 1344 437 packedB = line437 := by decide +kernel
def line438 : Int := lineData 438
theorem line438_eq : gramLine 1344 438 packedB = line438 := by decide +kernel
def line439 : Int := lineData 439
theorem line439_eq : gramLine 1344 439 packedB = line439 := by decide +kernel
def linesBlock87 : List Int := [line435, line436, line437, line438, line439]
theorem linesBlock87_eq : ((List.range 5).map fun i => gramLine 1344 (435+i) packedB) = linesBlock87 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock87, line435_eq, line436_eq, line437_eq, line438_eq, line439_eq]
end Stage8Universal.D512
