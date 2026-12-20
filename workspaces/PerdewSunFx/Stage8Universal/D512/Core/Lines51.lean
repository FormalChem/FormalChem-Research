import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line255 : Int := lineData 255
theorem line255_eq : gramLine 1344 255 packedB = line255 := by decide +kernel
def line256 : Int := lineData 256
theorem line256_eq : gramLine 1344 256 packedB = line256 := by decide +kernel
def line257 : Int := lineData 257
theorem line257_eq : gramLine 1344 257 packedB = line257 := by decide +kernel
def line258 : Int := lineData 258
theorem line258_eq : gramLine 1344 258 packedB = line258 := by decide +kernel
def line259 : Int := lineData 259
theorem line259_eq : gramLine 1344 259 packedB = line259 := by decide +kernel
def linesBlock51 : List Int := [line255, line256, line257, line258, line259]
theorem linesBlock51_eq : ((List.range 5).map fun i => gramLine 1344 (255+i) packedB) = linesBlock51 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock51, line255_eq, line256_eq, line257_eq, line258_eq, line259_eq]
end Stage8Universal.D512
