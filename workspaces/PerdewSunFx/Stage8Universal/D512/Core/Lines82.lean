import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line410 : Int := lineData 410
theorem line410_eq : gramLine 1344 410 packedB = line410 := by decide +kernel
def line411 : Int := lineData 411
theorem line411_eq : gramLine 1344 411 packedB = line411 := by decide +kernel
def line412 : Int := lineData 412
theorem line412_eq : gramLine 1344 412 packedB = line412 := by decide +kernel
def line413 : Int := lineData 413
theorem line413_eq : gramLine 1344 413 packedB = line413 := by decide +kernel
def line414 : Int := lineData 414
theorem line414_eq : gramLine 1344 414 packedB = line414 := by decide +kernel
def linesBlock82 : List Int := [line410, line411, line412, line413, line414]
theorem linesBlock82_eq : ((List.range 5).map fun i => gramLine 1344 (410+i) packedB) = linesBlock82 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock82, line410_eq, line411_eq, line412_eq, line413_eq, line414_eq]
end Stage8Universal.D512
