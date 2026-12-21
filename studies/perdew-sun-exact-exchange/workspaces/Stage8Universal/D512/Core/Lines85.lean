import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line425 : Int := lineData 425
theorem line425_eq : gramLine 1344 425 packedB = line425 := by decide +kernel
def line426 : Int := lineData 426
theorem line426_eq : gramLine 1344 426 packedB = line426 := by decide +kernel
def line427 : Int := lineData 427
theorem line427_eq : gramLine 1344 427 packedB = line427 := by decide +kernel
def line428 : Int := lineData 428
theorem line428_eq : gramLine 1344 428 packedB = line428 := by decide +kernel
def line429 : Int := lineData 429
theorem line429_eq : gramLine 1344 429 packedB = line429 := by decide +kernel
def linesBlock85 : List Int := [line425, line426, line427, line428, line429]
theorem linesBlock85_eq : ((List.range 5).map fun i => gramLine 1344 (425+i) packedB) = linesBlock85 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock85, line425_eq, line426_eq, line427_eq, line428_eq, line429_eq]
end Stage8Universal.D512
