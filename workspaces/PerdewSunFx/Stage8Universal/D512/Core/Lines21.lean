import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line105 : Int := lineData 105
theorem line105_eq : gramLine 1344 105 packedB = line105 := by decide +kernel
def line106 : Int := lineData 106
theorem line106_eq : gramLine 1344 106 packedB = line106 := by decide +kernel
def line107 : Int := lineData 107
theorem line107_eq : gramLine 1344 107 packedB = line107 := by decide +kernel
def line108 : Int := lineData 108
theorem line108_eq : gramLine 1344 108 packedB = line108 := by decide +kernel
def line109 : Int := lineData 109
theorem line109_eq : gramLine 1344 109 packedB = line109 := by decide +kernel
def linesBlock21 : List Int := [line105, line106, line107, line108, line109]
theorem linesBlock21_eq : ((List.range 5).map fun i => gramLine 1344 (105+i) packedB) = linesBlock21 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock21, line105_eq, line106_eq, line107_eq, line108_eq, line109_eq]
end Stage8Universal.D512
