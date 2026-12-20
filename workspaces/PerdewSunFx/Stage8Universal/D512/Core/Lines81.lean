import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line405 : Int := lineData 405
theorem line405_eq : gramLine 1344 405 packedB = line405 := by decide +kernel
def line406 : Int := lineData 406
theorem line406_eq : gramLine 1344 406 packedB = line406 := by decide +kernel
def line407 : Int := lineData 407
theorem line407_eq : gramLine 1344 407 packedB = line407 := by decide +kernel
def line408 : Int := lineData 408
theorem line408_eq : gramLine 1344 408 packedB = line408 := by decide +kernel
def line409 : Int := lineData 409
theorem line409_eq : gramLine 1344 409 packedB = line409 := by decide +kernel
def linesBlock81 : List Int := [line405, line406, line407, line408, line409]
theorem linesBlock81_eq : ((List.range 5).map fun i => gramLine 1344 (405+i) packedB) = linesBlock81 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock81, line405_eq, line406_eq, line407_eq, line408_eq, line409_eq]
end Stage8Universal.D512
