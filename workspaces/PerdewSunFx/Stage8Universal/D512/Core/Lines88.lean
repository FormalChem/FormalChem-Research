import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line440 : Int := lineData 440
theorem line440_eq : gramLine 1344 440 packedB = line440 := by decide +kernel
def line441 : Int := lineData 441
theorem line441_eq : gramLine 1344 441 packedB = line441 := by decide +kernel
def line442 : Int := lineData 442
theorem line442_eq : gramLine 1344 442 packedB = line442 := by decide +kernel
def line443 : Int := lineData 443
theorem line443_eq : gramLine 1344 443 packedB = line443 := by decide +kernel
def line444 : Int := lineData 444
theorem line444_eq : gramLine 1344 444 packedB = line444 := by decide +kernel
def linesBlock88 : List Int := [line440, line441, line442, line443, line444]
theorem linesBlock88_eq : ((List.range 5).map fun i => gramLine 1344 (440+i) packedB) = linesBlock88 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock88, line440_eq, line441_eq, line442_eq, line443_eq, line444_eq]
end Stage8Universal.D512
