import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line270 : Int := lineData 270
theorem line270_eq : gramLine 1344 270 packedB = line270 := by decide +kernel
def line271 : Int := lineData 271
theorem line271_eq : gramLine 1344 271 packedB = line271 := by decide +kernel
def line272 : Int := lineData 272
theorem line272_eq : gramLine 1344 272 packedB = line272 := by decide +kernel
def line273 : Int := lineData 273
theorem line273_eq : gramLine 1344 273 packedB = line273 := by decide +kernel
def line274 : Int := lineData 274
theorem line274_eq : gramLine 1344 274 packedB = line274 := by decide +kernel
def linesBlock54 : List Int := [line270, line271, line272, line273, line274]
theorem linesBlock54_eq : ((List.range 5).map fun i => gramLine 1344 (270+i) packedB) = linesBlock54 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock54, line270_eq, line271_eq, line272_eq, line273_eq, line274_eq]
end Stage8Universal.D512
