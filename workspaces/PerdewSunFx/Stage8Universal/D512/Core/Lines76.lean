import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line380 : Int := lineData 380
theorem line380_eq : gramLine 1344 380 packedB = line380 := by decide +kernel
def line381 : Int := lineData 381
theorem line381_eq : gramLine 1344 381 packedB = line381 := by decide +kernel
def line382 : Int := lineData 382
theorem line382_eq : gramLine 1344 382 packedB = line382 := by decide +kernel
def line383 : Int := lineData 383
theorem line383_eq : gramLine 1344 383 packedB = line383 := by decide +kernel
def line384 : Int := lineData 384
theorem line384_eq : gramLine 1344 384 packedB = line384 := by decide +kernel
def linesBlock76 : List Int := [line380, line381, line382, line383, line384]
theorem linesBlock76_eq : ((List.range 5).map fun i => gramLine 1344 (380+i) packedB) = linesBlock76 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock76, line380_eq, line381_eq, line382_eq, line383_eq, line384_eq]
end Stage8Universal.D512
