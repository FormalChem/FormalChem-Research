import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line510 : Int := lineData 510
theorem line510_eq : gramLine 1344 510 packedB = line510 := by decide +kernel
def line511 : Int := lineData 511
theorem line511_eq : gramLine 1344 511 packedB = line511 := by decide +kernel
def linesBlock102 : List Int := [line510, line511]
theorem linesBlock102_eq : ((List.range 2).map fun i => gramLine 1344 (510+i) packedB) = linesBlock102 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock102, line510_eq, line511_eq]
end Stage8Universal.D512
