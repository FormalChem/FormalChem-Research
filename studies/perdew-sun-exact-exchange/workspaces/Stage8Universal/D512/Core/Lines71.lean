import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line355 : Int := lineData 355
theorem line355_eq : gramLine 1344 355 packedB = line355 := by decide +kernel
def line356 : Int := lineData 356
theorem line356_eq : gramLine 1344 356 packedB = line356 := by decide +kernel
def line357 : Int := lineData 357
theorem line357_eq : gramLine 1344 357 packedB = line357 := by decide +kernel
def line358 : Int := lineData 358
theorem line358_eq : gramLine 1344 358 packedB = line358 := by decide +kernel
def line359 : Int := lineData 359
theorem line359_eq : gramLine 1344 359 packedB = line359 := by decide +kernel
def linesBlock71 : List Int := [line355, line356, line357, line358, line359]
theorem linesBlock71_eq : ((List.range 5).map fun i => gramLine 1344 (355+i) packedB) = linesBlock71 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock71, line355_eq, line356_eq, line357_eq, line358_eq, line359_eq]
end Stage8Universal.D512
