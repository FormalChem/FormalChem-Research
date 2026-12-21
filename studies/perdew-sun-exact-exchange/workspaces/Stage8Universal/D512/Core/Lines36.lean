import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line180 : Int := lineData 180
theorem line180_eq : gramLine 1344 180 packedB = line180 := by decide +kernel
def line181 : Int := lineData 181
theorem line181_eq : gramLine 1344 181 packedB = line181 := by decide +kernel
def line182 : Int := lineData 182
theorem line182_eq : gramLine 1344 182 packedB = line182 := by decide +kernel
def line183 : Int := lineData 183
theorem line183_eq : gramLine 1344 183 packedB = line183 := by decide +kernel
def line184 : Int := lineData 184
theorem line184_eq : gramLine 1344 184 packedB = line184 := by decide +kernel
def linesBlock36 : List Int := [line180, line181, line182, line183, line184]
theorem linesBlock36_eq : ((List.range 5).map fun i => gramLine 1344 (180+i) packedB) = linesBlock36 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock36, line180_eq, line181_eq, line182_eq, line183_eq, line184_eq]
end Stage8Universal.D512
