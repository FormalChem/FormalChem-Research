import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line20 : Int := lineData 20
theorem line20_eq : gramLine 1344 20 packedB = line20 := by decide +kernel
def line21 : Int := lineData 21
theorem line21_eq : gramLine 1344 21 packedB = line21 := by decide +kernel
def line22 : Int := lineData 22
theorem line22_eq : gramLine 1344 22 packedB = line22 := by decide +kernel
def line23 : Int := lineData 23
theorem line23_eq : gramLine 1344 23 packedB = line23 := by decide +kernel
def line24 : Int := lineData 24
theorem line24_eq : gramLine 1344 24 packedB = line24 := by decide +kernel
def linesBlock4 : List Int := [line20, line21, line22, line23, line24]
theorem linesBlock4_eq : ((List.range 5).map fun i => gramLine 1344 (20+i) packedB) = linesBlock4 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock4, line20_eq, line21_eq, line22_eq, line23_eq, line24_eq]
end Stage8Universal.D512
