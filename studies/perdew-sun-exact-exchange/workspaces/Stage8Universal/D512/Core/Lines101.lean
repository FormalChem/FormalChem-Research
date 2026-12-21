import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line505 : Int := lineData 505
theorem line505_eq : gramLine 1344 505 packedB = line505 := by decide +kernel
def line506 : Int := lineData 506
theorem line506_eq : gramLine 1344 506 packedB = line506 := by decide +kernel
def line507 : Int := lineData 507
theorem line507_eq : gramLine 1344 507 packedB = line507 := by decide +kernel
def line508 : Int := lineData 508
theorem line508_eq : gramLine 1344 508 packedB = line508 := by decide +kernel
def line509 : Int := lineData 509
theorem line509_eq : gramLine 1344 509 packedB = line509 := by decide +kernel
def linesBlock101 : List Int := [line505, line506, line507, line508, line509]
theorem linesBlock101_eq : ((List.range 5).map fun i => gramLine 1344 (505+i) packedB) = linesBlock101 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock101, line505_eq, line506_eq, line507_eq, line508_eq, line509_eq]
end Stage8Universal.D512
