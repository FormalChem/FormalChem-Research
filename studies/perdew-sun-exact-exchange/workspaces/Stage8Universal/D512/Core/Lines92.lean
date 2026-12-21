import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line460 : Int := lineData 460
theorem line460_eq : gramLine 1344 460 packedB = line460 := by decide +kernel
def line461 : Int := lineData 461
theorem line461_eq : gramLine 1344 461 packedB = line461 := by decide +kernel
def line462 : Int := lineData 462
theorem line462_eq : gramLine 1344 462 packedB = line462 := by decide +kernel
def line463 : Int := lineData 463
theorem line463_eq : gramLine 1344 463 packedB = line463 := by decide +kernel
def line464 : Int := lineData 464
theorem line464_eq : gramLine 1344 464 packedB = line464 := by decide +kernel
def linesBlock92 : List Int := [line460, line461, line462, line463, line464]
theorem linesBlock92_eq : ((List.range 5).map fun i => gramLine 1344 (460+i) packedB) = linesBlock92 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock92, line460_eq, line461_eq, line462_eq, line463_eq, line464_eq]
end Stage8Universal.D512
