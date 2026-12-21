import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line365 : Int := lineData 365
theorem line365_eq : gramLine 1344 365 packedB = line365 := by decide +kernel
def line366 : Int := lineData 366
theorem line366_eq : gramLine 1344 366 packedB = line366 := by decide +kernel
def line367 : Int := lineData 367
theorem line367_eq : gramLine 1344 367 packedB = line367 := by decide +kernel
def line368 : Int := lineData 368
theorem line368_eq : gramLine 1344 368 packedB = line368 := by decide +kernel
def line369 : Int := lineData 369
theorem line369_eq : gramLine 1344 369 packedB = line369 := by decide +kernel
def linesBlock73 : List Int := [line365, line366, line367, line368, line369]
theorem linesBlock73_eq : ((List.range 5).map fun i => gramLine 1344 (365+i) packedB) = linesBlock73 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock73, line365_eq, line366_eq, line367_eq, line368_eq, line369_eq]
end Stage8Universal.D512
