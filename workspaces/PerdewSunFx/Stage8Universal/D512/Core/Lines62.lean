import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line310 : Int := lineData 310
theorem line310_eq : gramLine 1344 310 packedB = line310 := by decide +kernel
def line311 : Int := lineData 311
theorem line311_eq : gramLine 1344 311 packedB = line311 := by decide +kernel
def line312 : Int := lineData 312
theorem line312_eq : gramLine 1344 312 packedB = line312 := by decide +kernel
def line313 : Int := lineData 313
theorem line313_eq : gramLine 1344 313 packedB = line313 := by decide +kernel
def line314 : Int := lineData 314
theorem line314_eq : gramLine 1344 314 packedB = line314 := by decide +kernel
def linesBlock62 : List Int := [line310, line311, line312, line313, line314]
theorem linesBlock62_eq : ((List.range 5).map fun i => gramLine 1344 (310+i) packedB) = linesBlock62 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock62, line310_eq, line311_eq, line312_eq, line313_eq, line314_eq]
end Stage8Universal.D512
