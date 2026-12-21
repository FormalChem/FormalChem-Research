import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line275 : Int := lineData 275
theorem line275_eq : gramLine 1344 275 packedB = line275 := by decide +kernel
def line276 : Int := lineData 276
theorem line276_eq : gramLine 1344 276 packedB = line276 := by decide +kernel
def line277 : Int := lineData 277
theorem line277_eq : gramLine 1344 277 packedB = line277 := by decide +kernel
def line278 : Int := lineData 278
theorem line278_eq : gramLine 1344 278 packedB = line278 := by decide +kernel
def line279 : Int := lineData 279
theorem line279_eq : gramLine 1344 279 packedB = line279 := by decide +kernel
def linesBlock55 : List Int := [line275, line276, line277, line278, line279]
theorem linesBlock55_eq : ((List.range 5).map fun i => gramLine 1344 (275+i) packedB) = linesBlock55 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock55, line275_eq, line276_eq, line277_eq, line278_eq, line279_eq]
end Stage8Universal.D512
