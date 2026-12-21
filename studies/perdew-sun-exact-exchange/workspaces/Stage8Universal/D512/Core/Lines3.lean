import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line15 : Int := lineData 15
theorem line15_eq : gramLine 1344 15 packedB = line15 := by decide +kernel
def line16 : Int := lineData 16
theorem line16_eq : gramLine 1344 16 packedB = line16 := by decide +kernel
def line17 : Int := lineData 17
theorem line17_eq : gramLine 1344 17 packedB = line17 := by decide +kernel
def line18 : Int := lineData 18
theorem line18_eq : gramLine 1344 18 packedB = line18 := by decide +kernel
def line19 : Int := lineData 19
theorem line19_eq : gramLine 1344 19 packedB = line19 := by decide +kernel
def linesBlock3 : List Int := [line15, line16, line17, line18, line19]
theorem linesBlock3_eq : ((List.range 5).map fun i => gramLine 1344 (15+i) packedB) = linesBlock3 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock3, line15_eq, line16_eq, line17_eq, line18_eq, line19_eq]
end Stage8Universal.D512
