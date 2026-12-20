import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line240 : Int := lineData 240
theorem line240_eq : gramLine 1344 240 packedB = line240 := by decide +kernel
def line241 : Int := lineData 241
theorem line241_eq : gramLine 1344 241 packedB = line241 := by decide +kernel
def line242 : Int := lineData 242
theorem line242_eq : gramLine 1344 242 packedB = line242 := by decide +kernel
def line243 : Int := lineData 243
theorem line243_eq : gramLine 1344 243 packedB = line243 := by decide +kernel
def line244 : Int := lineData 244
theorem line244_eq : gramLine 1344 244 packedB = line244 := by decide +kernel
def linesBlock48 : List Int := [line240, line241, line242, line243, line244]
theorem linesBlock48_eq : ((List.range 5).map fun i => gramLine 1344 (240+i) packedB) = linesBlock48 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock48, line240_eq, line241_eq, line242_eq, line243_eq, line244_eq]
end Stage8Universal.D512
