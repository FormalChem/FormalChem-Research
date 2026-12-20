import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line385 : Int := lineData 385
theorem line385_eq : gramLine 1344 385 packedB = line385 := by decide +kernel
def line386 : Int := lineData 386
theorem line386_eq : gramLine 1344 386 packedB = line386 := by decide +kernel
def line387 : Int := lineData 387
theorem line387_eq : gramLine 1344 387 packedB = line387 := by decide +kernel
def line388 : Int := lineData 388
theorem line388_eq : gramLine 1344 388 packedB = line388 := by decide +kernel
def line389 : Int := lineData 389
theorem line389_eq : gramLine 1344 389 packedB = line389 := by decide +kernel
def linesBlock77 : List Int := [line385, line386, line387, line388, line389]
theorem linesBlock77_eq : ((List.range 5).map fun i => gramLine 1344 (385+i) packedB) = linesBlock77 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock77, line385_eq, line386_eq, line387_eq, line388_eq, line389_eq]
end Stage8Universal.D512
