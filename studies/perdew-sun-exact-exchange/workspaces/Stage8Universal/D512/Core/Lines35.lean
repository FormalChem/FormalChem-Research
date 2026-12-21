import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line175 : Int := lineData 175
theorem line175_eq : gramLine 1344 175 packedB = line175 := by decide +kernel
def line176 : Int := lineData 176
theorem line176_eq : gramLine 1344 176 packedB = line176 := by decide +kernel
def line177 : Int := lineData 177
theorem line177_eq : gramLine 1344 177 packedB = line177 := by decide +kernel
def line178 : Int := lineData 178
theorem line178_eq : gramLine 1344 178 packedB = line178 := by decide +kernel
def line179 : Int := lineData 179
theorem line179_eq : gramLine 1344 179 packedB = line179 := by decide +kernel
def linesBlock35 : List Int := [line175, line176, line177, line178, line179]
theorem linesBlock35_eq : ((List.range 5).map fun i => gramLine 1344 (175+i) packedB) = linesBlock35 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock35, line175_eq, line176_eq, line177_eq, line178_eq, line179_eq]
end Stage8Universal.D512
