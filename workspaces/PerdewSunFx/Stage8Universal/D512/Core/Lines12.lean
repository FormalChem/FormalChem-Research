import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line60 : Int := lineData 60
theorem line60_eq : gramLine 1344 60 packedB = line60 := by decide +kernel
def line61 : Int := lineData 61
theorem line61_eq : gramLine 1344 61 packedB = line61 := by decide +kernel
def line62 : Int := lineData 62
theorem line62_eq : gramLine 1344 62 packedB = line62 := by decide +kernel
def line63 : Int := lineData 63
theorem line63_eq : gramLine 1344 63 packedB = line63 := by decide +kernel
def line64 : Int := lineData 64
theorem line64_eq : gramLine 1344 64 packedB = line64 := by decide +kernel
def linesBlock12 : List Int := [line60, line61, line62, line63, line64]
theorem linesBlock12_eq : ((List.range 5).map fun i => gramLine 1344 (60+i) packedB) = linesBlock12 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock12, line60_eq, line61_eq, line62_eq, line63_eq, line64_eq]
end Stage8Universal.D512
