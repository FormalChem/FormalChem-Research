import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line395 : Int := lineData 395
theorem line395_eq : gramLine 1344 395 packedB = line395 := by decide +kernel
def line396 : Int := lineData 396
theorem line396_eq : gramLine 1344 396 packedB = line396 := by decide +kernel
def line397 : Int := lineData 397
theorem line397_eq : gramLine 1344 397 packedB = line397 := by decide +kernel
def line398 : Int := lineData 398
theorem line398_eq : gramLine 1344 398 packedB = line398 := by decide +kernel
def line399 : Int := lineData 399
theorem line399_eq : gramLine 1344 399 packedB = line399 := by decide +kernel
def linesBlock79 : List Int := [line395, line396, line397, line398, line399]
theorem linesBlock79_eq : ((List.range 5).map fun i => gramLine 1344 (395+i) packedB) = linesBlock79 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock79, line395_eq, line396_eq, line397_eq, line398_eq, line399_eq]
end Stage8Universal.D512
