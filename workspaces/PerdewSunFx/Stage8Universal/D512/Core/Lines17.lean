import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line85 : Int := lineData 85
theorem line85_eq : gramLine 1344 85 packedB = line85 := by decide +kernel
def line86 : Int := lineData 86
theorem line86_eq : gramLine 1344 86 packedB = line86 := by decide +kernel
def line87 : Int := lineData 87
theorem line87_eq : gramLine 1344 87 packedB = line87 := by decide +kernel
def line88 : Int := lineData 88
theorem line88_eq : gramLine 1344 88 packedB = line88 := by decide +kernel
def line89 : Int := lineData 89
theorem line89_eq : gramLine 1344 89 packedB = line89 := by decide +kernel
def linesBlock17 : List Int := [line85, line86, line87, line88, line89]
theorem linesBlock17_eq : ((List.range 5).map fun i => gramLine 1344 (85+i) packedB) = linesBlock17 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock17, line85_eq, line86_eq, line87_eq, line88_eq, line89_eq]
end Stage8Universal.D512
