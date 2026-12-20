import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line245 : Int := lineData 245
theorem line245_eq : gramLine 1344 245 packedB = line245 := by decide +kernel
def line246 : Int := lineData 246
theorem line246_eq : gramLine 1344 246 packedB = line246 := by decide +kernel
def line247 : Int := lineData 247
theorem line247_eq : gramLine 1344 247 packedB = line247 := by decide +kernel
def line248 : Int := lineData 248
theorem line248_eq : gramLine 1344 248 packedB = line248 := by decide +kernel
def line249 : Int := lineData 249
theorem line249_eq : gramLine 1344 249 packedB = line249 := by decide +kernel
def linesBlock49 : List Int := [line245, line246, line247, line248, line249]
theorem linesBlock49_eq : ((List.range 5).map fun i => gramLine 1344 (245+i) packedB) = linesBlock49 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock49, line245_eq, line246_eq, line247_eq, line248_eq, line249_eq]
end Stage8Universal.D512
