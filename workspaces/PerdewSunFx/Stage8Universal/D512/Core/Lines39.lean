import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line195 : Int := lineData 195
theorem line195_eq : gramLine 1344 195 packedB = line195 := by decide +kernel
def line196 : Int := lineData 196
theorem line196_eq : gramLine 1344 196 packedB = line196 := by decide +kernel
def line197 : Int := lineData 197
theorem line197_eq : gramLine 1344 197 packedB = line197 := by decide +kernel
def line198 : Int := lineData 198
theorem line198_eq : gramLine 1344 198 packedB = line198 := by decide +kernel
def line199 : Int := lineData 199
theorem line199_eq : gramLine 1344 199 packedB = line199 := by decide +kernel
def linesBlock39 : List Int := [line195, line196, line197, line198, line199]
theorem linesBlock39_eq : ((List.range 5).map fun i => gramLine 1344 (195+i) packedB) = linesBlock39 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock39, line195_eq, line196_eq, line197_eq, line198_eq, line199_eq]
end Stage8Universal.D512
