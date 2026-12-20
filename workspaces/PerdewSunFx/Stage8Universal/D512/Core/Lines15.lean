import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line75 : Int := lineData 75
theorem line75_eq : gramLine 1344 75 packedB = line75 := by decide +kernel
def line76 : Int := lineData 76
theorem line76_eq : gramLine 1344 76 packedB = line76 := by decide +kernel
def line77 : Int := lineData 77
theorem line77_eq : gramLine 1344 77 packedB = line77 := by decide +kernel
def line78 : Int := lineData 78
theorem line78_eq : gramLine 1344 78 packedB = line78 := by decide +kernel
def line79 : Int := lineData 79
theorem line79_eq : gramLine 1344 79 packedB = line79 := by decide +kernel
def linesBlock15 : List Int := [line75, line76, line77, line78, line79]
theorem linesBlock15_eq : ((List.range 5).map fun i => gramLine 1344 (75+i) packedB) = linesBlock15 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock15, line75_eq, line76_eq, line77_eq, line78_eq, line79_eq]
end Stage8Universal.D512
