import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line455 : Int := lineData 455
theorem line455_eq : gramLine 1344 455 packedB = line455 := by decide +kernel
def line456 : Int := lineData 456
theorem line456_eq : gramLine 1344 456 packedB = line456 := by decide +kernel
def line457 : Int := lineData 457
theorem line457_eq : gramLine 1344 457 packedB = line457 := by decide +kernel
def line458 : Int := lineData 458
theorem line458_eq : gramLine 1344 458 packedB = line458 := by decide +kernel
def line459 : Int := lineData 459
theorem line459_eq : gramLine 1344 459 packedB = line459 := by decide +kernel
def linesBlock91 : List Int := [line455, line456, line457, line458, line459]
theorem linesBlock91_eq : ((List.range 5).map fun i => gramLine 1344 (455+i) packedB) = linesBlock91 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock91, line455_eq, line456_eq, line457_eq, line458_eq, line459_eq]
end Stage8Universal.D512
