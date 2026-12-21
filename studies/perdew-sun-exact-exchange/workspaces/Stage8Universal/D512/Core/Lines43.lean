import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line215 : Int := lineData 215
theorem line215_eq : gramLine 1344 215 packedB = line215 := by decide +kernel
def line216 : Int := lineData 216
theorem line216_eq : gramLine 1344 216 packedB = line216 := by decide +kernel
def line217 : Int := lineData 217
theorem line217_eq : gramLine 1344 217 packedB = line217 := by decide +kernel
def line218 : Int := lineData 218
theorem line218_eq : gramLine 1344 218 packedB = line218 := by decide +kernel
def line219 : Int := lineData 219
theorem line219_eq : gramLine 1344 219 packedB = line219 := by decide +kernel
def linesBlock43 : List Int := [line215, line216, line217, line218, line219]
theorem linesBlock43_eq : ((List.range 5).map fun i => gramLine 1344 (215+i) packedB) = linesBlock43 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock43, line215_eq, line216_eq, line217_eq, line218_eq, line219_eq]
end Stage8Universal.D512
