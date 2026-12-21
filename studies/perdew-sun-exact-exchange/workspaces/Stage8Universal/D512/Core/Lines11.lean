import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line55 : Int := lineData 55
theorem line55_eq : gramLine 1344 55 packedB = line55 := by decide +kernel
def line56 : Int := lineData 56
theorem line56_eq : gramLine 1344 56 packedB = line56 := by decide +kernel
def line57 : Int := lineData 57
theorem line57_eq : gramLine 1344 57 packedB = line57 := by decide +kernel
def line58 : Int := lineData 58
theorem line58_eq : gramLine 1344 58 packedB = line58 := by decide +kernel
def line59 : Int := lineData 59
theorem line59_eq : gramLine 1344 59 packedB = line59 := by decide +kernel
def linesBlock11 : List Int := [line55, line56, line57, line58, line59]
theorem linesBlock11_eq : ((List.range 5).map fun i => gramLine 1344 (55+i) packedB) = linesBlock11 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock11, line55_eq, line56_eq, line57_eq, line58_eq, line59_eq]
end Stage8Universal.D512
