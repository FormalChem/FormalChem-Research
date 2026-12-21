import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line0 : Int := lineData 0
theorem line0_eq : gramLine 1344 0 packedB = line0 := by decide +kernel
def line1 : Int := lineData 1
theorem line1_eq : gramLine 1344 1 packedB = line1 := by decide +kernel
def line2 : Int := lineData 2
theorem line2_eq : gramLine 1344 2 packedB = line2 := by decide +kernel
def line3 : Int := lineData 3
theorem line3_eq : gramLine 1344 3 packedB = line3 := by decide +kernel
def line4 : Int := lineData 4
theorem line4_eq : gramLine 1344 4 packedB = line4 := by decide +kernel
def linesBlock0 : List Int := [line0, line1, line2, line3, line4]
theorem linesBlock0_eq : ((List.range 5).map fun i => gramLine 1344 (0+i) packedB) = linesBlock0 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock0, line0_eq, line1_eq, line2_eq, line3_eq, line4_eq]
end Stage8Universal.D512
