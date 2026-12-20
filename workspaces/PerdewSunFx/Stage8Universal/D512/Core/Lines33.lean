import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line165 : Int := lineData 165
theorem line165_eq : gramLine 1344 165 packedB = line165 := by decide +kernel
def line166 : Int := lineData 166
theorem line166_eq : gramLine 1344 166 packedB = line166 := by decide +kernel
def line167 : Int := lineData 167
theorem line167_eq : gramLine 1344 167 packedB = line167 := by decide +kernel
def line168 : Int := lineData 168
theorem line168_eq : gramLine 1344 168 packedB = line168 := by decide +kernel
def line169 : Int := lineData 169
theorem line169_eq : gramLine 1344 169 packedB = line169 := by decide +kernel
def linesBlock33 : List Int := [line165, line166, line167, line168, line169]
theorem linesBlock33_eq : ((List.range 5).map fun i => gramLine 1344 (165+i) packedB) = linesBlock33 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock33, line165_eq, line166_eq, line167_eq, line168_eq, line169_eq]
end Stage8Universal.D512
