import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line120 : Int := lineData 120
theorem line120_eq : gramLine 1344 120 packedB = line120 := by decide +kernel
def line121 : Int := lineData 121
theorem line121_eq : gramLine 1344 121 packedB = line121 := by decide +kernel
def line122 : Int := lineData 122
theorem line122_eq : gramLine 1344 122 packedB = line122 := by decide +kernel
def line123 : Int := lineData 123
theorem line123_eq : gramLine 1344 123 packedB = line123 := by decide +kernel
def line124 : Int := lineData 124
theorem line124_eq : gramLine 1344 124 packedB = line124 := by decide +kernel
def linesBlock24 : List Int := [line120, line121, line122, line123, line124]
theorem linesBlock24_eq : ((List.range 5).map fun i => gramLine 1344 (120+i) packedB) = linesBlock24 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock24, line120_eq, line121_eq, line122_eq, line123_eq, line124_eq]
end Stage8Universal.D512
