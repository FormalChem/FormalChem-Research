import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line330 : Int := lineData 330
theorem line330_eq : gramLine 1344 330 packedB = line330 := by decide +kernel
def line331 : Int := lineData 331
theorem line331_eq : gramLine 1344 331 packedB = line331 := by decide +kernel
def line332 : Int := lineData 332
theorem line332_eq : gramLine 1344 332 packedB = line332 := by decide +kernel
def line333 : Int := lineData 333
theorem line333_eq : gramLine 1344 333 packedB = line333 := by decide +kernel
def line334 : Int := lineData 334
theorem line334_eq : gramLine 1344 334 packedB = line334 := by decide +kernel
def linesBlock66 : List Int := [line330, line331, line332, line333, line334]
theorem linesBlock66_eq : ((List.range 5).map fun i => gramLine 1344 (330+i) packedB) = linesBlock66 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock66, line330_eq, line331_eq, line332_eq, line333_eq, line334_eq]
end Stage8Universal.D512
