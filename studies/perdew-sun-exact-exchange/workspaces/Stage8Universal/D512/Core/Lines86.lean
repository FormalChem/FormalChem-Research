import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line430 : Int := lineData 430
theorem line430_eq : gramLine 1344 430 packedB = line430 := by decide +kernel
def line431 : Int := lineData 431
theorem line431_eq : gramLine 1344 431 packedB = line431 := by decide +kernel
def line432 : Int := lineData 432
theorem line432_eq : gramLine 1344 432 packedB = line432 := by decide +kernel
def line433 : Int := lineData 433
theorem line433_eq : gramLine 1344 433 packedB = line433 := by decide +kernel
def line434 : Int := lineData 434
theorem line434_eq : gramLine 1344 434 packedB = line434 := by decide +kernel
def linesBlock86 : List Int := [line430, line431, line432, line433, line434]
theorem linesBlock86_eq : ((List.range 5).map fun i => gramLine 1344 (430+i) packedB) = linesBlock86 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock86, line430_eq, line431_eq, line432_eq, line433_eq, line434_eq]
end Stage8Universal.D512
