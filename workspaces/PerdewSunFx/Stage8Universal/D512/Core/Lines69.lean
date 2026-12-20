import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line345 : Int := lineData 345
theorem line345_eq : gramLine 1344 345 packedB = line345 := by decide +kernel
def line346 : Int := lineData 346
theorem line346_eq : gramLine 1344 346 packedB = line346 := by decide +kernel
def line347 : Int := lineData 347
theorem line347_eq : gramLine 1344 347 packedB = line347 := by decide +kernel
def line348 : Int := lineData 348
theorem line348_eq : gramLine 1344 348 packedB = line348 := by decide +kernel
def line349 : Int := lineData 349
theorem line349_eq : gramLine 1344 349 packedB = line349 := by decide +kernel
def linesBlock69 : List Int := [line345, line346, line347, line348, line349]
theorem linesBlock69_eq : ((List.range 5).map fun i => gramLine 1344 (345+i) packedB) = linesBlock69 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock69, line345_eq, line346_eq, line347_eq, line348_eq, line349_eq]
end Stage8Universal.D512
