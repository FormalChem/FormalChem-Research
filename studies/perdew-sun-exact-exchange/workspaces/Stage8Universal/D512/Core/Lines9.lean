import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line45 : Int := lineData 45
theorem line45_eq : gramLine 1344 45 packedB = line45 := by decide +kernel
def line46 : Int := lineData 46
theorem line46_eq : gramLine 1344 46 packedB = line46 := by decide +kernel
def line47 : Int := lineData 47
theorem line47_eq : gramLine 1344 47 packedB = line47 := by decide +kernel
def line48 : Int := lineData 48
theorem line48_eq : gramLine 1344 48 packedB = line48 := by decide +kernel
def line49 : Int := lineData 49
theorem line49_eq : gramLine 1344 49 packedB = line49 := by decide +kernel
def linesBlock9 : List Int := [line45, line46, line47, line48, line49]
theorem linesBlock9_eq : ((List.range 5).map fun i => gramLine 1344 (45+i) packedB) = linesBlock9 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock9, line45_eq, line46_eq, line47_eq, line48_eq, line49_eq]
end Stage8Universal.D512
