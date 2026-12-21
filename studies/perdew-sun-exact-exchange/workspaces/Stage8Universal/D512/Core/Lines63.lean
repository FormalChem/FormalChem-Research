import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line315 : Int := lineData 315
theorem line315_eq : gramLine 1344 315 packedB = line315 := by decide +kernel
def line316 : Int := lineData 316
theorem line316_eq : gramLine 1344 316 packedB = line316 := by decide +kernel
def line317 : Int := lineData 317
theorem line317_eq : gramLine 1344 317 packedB = line317 := by decide +kernel
def line318 : Int := lineData 318
theorem line318_eq : gramLine 1344 318 packedB = line318 := by decide +kernel
def line319 : Int := lineData 319
theorem line319_eq : gramLine 1344 319 packedB = line319 := by decide +kernel
def linesBlock63 : List Int := [line315, line316, line317, line318, line319]
theorem linesBlock63_eq : ((List.range 5).map fun i => gramLine 1344 (315+i) packedB) = linesBlock63 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock63, line315_eq, line316_eq, line317_eq, line318_eq, line319_eq]
end Stage8Universal.D512
