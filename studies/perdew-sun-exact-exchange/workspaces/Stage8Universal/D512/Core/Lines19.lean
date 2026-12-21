import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line95 : Int := lineData 95
theorem line95_eq : gramLine 1344 95 packedB = line95 := by decide +kernel
def line96 : Int := lineData 96
theorem line96_eq : gramLine 1344 96 packedB = line96 := by decide +kernel
def line97 : Int := lineData 97
theorem line97_eq : gramLine 1344 97 packedB = line97 := by decide +kernel
def line98 : Int := lineData 98
theorem line98_eq : gramLine 1344 98 packedB = line98 := by decide +kernel
def line99 : Int := lineData 99
theorem line99_eq : gramLine 1344 99 packedB = line99 := by decide +kernel
def linesBlock19 : List Int := [line95, line96, line97, line98, line99]
theorem linesBlock19_eq : ((List.range 5).map fun i => gramLine 1344 (95+i) packedB) = linesBlock19 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock19, line95_eq, line96_eq, line97_eq, line98_eq, line99_eq]
end Stage8Universal.D512
