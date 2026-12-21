import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line445 : Int := lineData 445
theorem line445_eq : gramLine 1344 445 packedB = line445 := by decide +kernel
def line446 : Int := lineData 446
theorem line446_eq : gramLine 1344 446 packedB = line446 := by decide +kernel
def line447 : Int := lineData 447
theorem line447_eq : gramLine 1344 447 packedB = line447 := by decide +kernel
def line448 : Int := lineData 448
theorem line448_eq : gramLine 1344 448 packedB = line448 := by decide +kernel
def line449 : Int := lineData 449
theorem line449_eq : gramLine 1344 449 packedB = line449 := by decide +kernel
def linesBlock89 : List Int := [line445, line446, line447, line448, line449]
theorem linesBlock89_eq : ((List.range 5).map fun i => gramLine 1344 (445+i) packedB) = linesBlock89 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock89, line445_eq, line446_eq, line447_eq, line448_eq, line449_eq]
end Stage8Universal.D512
