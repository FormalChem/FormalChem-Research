import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line420 : Int := lineData 420
theorem line420_eq : gramLine 1344 420 packedB = line420 := by decide +kernel
def line421 : Int := lineData 421
theorem line421_eq : gramLine 1344 421 packedB = line421 := by decide +kernel
def line422 : Int := lineData 422
theorem line422_eq : gramLine 1344 422 packedB = line422 := by decide +kernel
def line423 : Int := lineData 423
theorem line423_eq : gramLine 1344 423 packedB = line423 := by decide +kernel
def line424 : Int := lineData 424
theorem line424_eq : gramLine 1344 424 packedB = line424 := by decide +kernel
def linesBlock84 : List Int := [line420, line421, line422, line423, line424]
theorem linesBlock84_eq : ((List.range 5).map fun i => gramLine 1344 (420+i) packedB) = linesBlock84 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock84, line420_eq, line421_eq, line422_eq, line423_eq, line424_eq]
end Stage8Universal.D512
