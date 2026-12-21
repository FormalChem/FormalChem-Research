import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line65 : Int := lineData 65
theorem line65_eq : gramLine 1344 65 packedB = line65 := by decide +kernel
def line66 : Int := lineData 66
theorem line66_eq : gramLine 1344 66 packedB = line66 := by decide +kernel
def line67 : Int := lineData 67
theorem line67_eq : gramLine 1344 67 packedB = line67 := by decide +kernel
def line68 : Int := lineData 68
theorem line68_eq : gramLine 1344 68 packedB = line68 := by decide +kernel
def line69 : Int := lineData 69
theorem line69_eq : gramLine 1344 69 packedB = line69 := by decide +kernel
def linesBlock13 : List Int := [line65, line66, line67, line68, line69]
theorem linesBlock13_eq : ((List.range 5).map fun i => gramLine 1344 (65+i) packedB) = linesBlock13 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock13, line65_eq, line66_eq, line67_eq, line68_eq, line69_eq]
end Stage8Universal.D512
