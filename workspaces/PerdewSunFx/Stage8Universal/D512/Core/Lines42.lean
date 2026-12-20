import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line210 : Int := lineData 210
theorem line210_eq : gramLine 1344 210 packedB = line210 := by decide +kernel
def line211 : Int := lineData 211
theorem line211_eq : gramLine 1344 211 packedB = line211 := by decide +kernel
def line212 : Int := lineData 212
theorem line212_eq : gramLine 1344 212 packedB = line212 := by decide +kernel
def line213 : Int := lineData 213
theorem line213_eq : gramLine 1344 213 packedB = line213 := by decide +kernel
def line214 : Int := lineData 214
theorem line214_eq : gramLine 1344 214 packedB = line214 := by decide +kernel
def linesBlock42 : List Int := [line210, line211, line212, line213, line214]
theorem linesBlock42_eq : ((List.range 5).map fun i => gramLine 1344 (210+i) packedB) = linesBlock42 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock42, line210_eq, line211_eq, line212_eq, line213_eq, line214_eq]
end Stage8Universal.D512
