import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line40 : Int := lineData 40
theorem line40_eq : gramLine 1344 40 packedB = line40 := by decide +kernel
def line41 : Int := lineData 41
theorem line41_eq : gramLine 1344 41 packedB = line41 := by decide +kernel
def line42 : Int := lineData 42
theorem line42_eq : gramLine 1344 42 packedB = line42 := by decide +kernel
def line43 : Int := lineData 43
theorem line43_eq : gramLine 1344 43 packedB = line43 := by decide +kernel
def line44 : Int := lineData 44
theorem line44_eq : gramLine 1344 44 packedB = line44 := by decide +kernel
def linesBlock8 : List Int := [line40, line41, line42, line43, line44]
theorem linesBlock8_eq : ((List.range 5).map fun i => gramLine 1344 (40+i) packedB) = linesBlock8 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock8, line40_eq, line41_eq, line42_eq, line43_eq, line44_eq]
end Stage8Universal.D512
