import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line500 : Int := lineData 500
theorem line500_eq : gramLine 1344 500 packedB = line500 := by decide +kernel
def line501 : Int := lineData 501
theorem line501_eq : gramLine 1344 501 packedB = line501 := by decide +kernel
def line502 : Int := lineData 502
theorem line502_eq : gramLine 1344 502 packedB = line502 := by decide +kernel
def line503 : Int := lineData 503
theorem line503_eq : gramLine 1344 503 packedB = line503 := by decide +kernel
def line504 : Int := lineData 504
theorem line504_eq : gramLine 1344 504 packedB = line504 := by decide +kernel
def linesBlock100 : List Int := [line500, line501, line502, line503, line504]
theorem linesBlock100_eq : ((List.range 5).map fun i => gramLine 1344 (500+i) packedB) = linesBlock100 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock100, line500_eq, line501_eq, line502_eq, line503_eq, line504_eq]
end Stage8Universal.D512
