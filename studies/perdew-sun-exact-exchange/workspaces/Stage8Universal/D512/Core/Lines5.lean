import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line25 : Int := lineData 25
theorem line25_eq : gramLine 1344 25 packedB = line25 := by decide +kernel
def line26 : Int := lineData 26
theorem line26_eq : gramLine 1344 26 packedB = line26 := by decide +kernel
def line27 : Int := lineData 27
theorem line27_eq : gramLine 1344 27 packedB = line27 := by decide +kernel
def line28 : Int := lineData 28
theorem line28_eq : gramLine 1344 28 packedB = line28 := by decide +kernel
def line29 : Int := lineData 29
theorem line29_eq : gramLine 1344 29 packedB = line29 := by decide +kernel
def linesBlock5 : List Int := [line25, line26, line27, line28, line29]
theorem linesBlock5_eq : ((List.range 5).map fun i => gramLine 1344 (25+i) packedB) = linesBlock5 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock5, line25_eq, line26_eq, line27_eq, line28_eq, line29_eq]
end Stage8Universal.D512
