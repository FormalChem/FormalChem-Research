import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line230 : Int := lineData 230
theorem line230_eq : gramLine 1344 230 packedB = line230 := by decide +kernel
def line231 : Int := lineData 231
theorem line231_eq : gramLine 1344 231 packedB = line231 := by decide +kernel
def line232 : Int := lineData 232
theorem line232_eq : gramLine 1344 232 packedB = line232 := by decide +kernel
def line233 : Int := lineData 233
theorem line233_eq : gramLine 1344 233 packedB = line233 := by decide +kernel
def line234 : Int := lineData 234
theorem line234_eq : gramLine 1344 234 packedB = line234 := by decide +kernel
def linesBlock46 : List Int := [line230, line231, line232, line233, line234]
theorem linesBlock46_eq : ((List.range 5).map fun i => gramLine 1344 (230+i) packedB) = linesBlock46 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock46, line230_eq, line231_eq, line232_eq, line233_eq, line234_eq]
end Stage8Universal.D512
