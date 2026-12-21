import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line145 : Int := lineData 145
theorem line145_eq : gramLine 1344 145 packedB = line145 := by decide +kernel
def line146 : Int := lineData 146
theorem line146_eq : gramLine 1344 146 packedB = line146 := by decide +kernel
def line147 : Int := lineData 147
theorem line147_eq : gramLine 1344 147 packedB = line147 := by decide +kernel
def line148 : Int := lineData 148
theorem line148_eq : gramLine 1344 148 packedB = line148 := by decide +kernel
def line149 : Int := lineData 149
theorem line149_eq : gramLine 1344 149 packedB = line149 := by decide +kernel
def linesBlock29 : List Int := [line145, line146, line147, line148, line149]
theorem linesBlock29_eq : ((List.range 5).map fun i => gramLine 1344 (145+i) packedB) = linesBlock29 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock29, line145_eq, line146_eq, line147_eq, line148_eq, line149_eq]
end Stage8Universal.D512
