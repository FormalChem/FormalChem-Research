import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line305 : Int := lineData 305
theorem line305_eq : gramLine 1344 305 packedB = line305 := by decide +kernel
def line306 : Int := lineData 306
theorem line306_eq : gramLine 1344 306 packedB = line306 := by decide +kernel
def line307 : Int := lineData 307
theorem line307_eq : gramLine 1344 307 packedB = line307 := by decide +kernel
def line308 : Int := lineData 308
theorem line308_eq : gramLine 1344 308 packedB = line308 := by decide +kernel
def line309 : Int := lineData 309
theorem line309_eq : gramLine 1344 309 packedB = line309 := by decide +kernel
def linesBlock61 : List Int := [line305, line306, line307, line308, line309]
theorem linesBlock61_eq : ((List.range 5).map fun i => gramLine 1344 (305+i) packedB) = linesBlock61 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock61, line305_eq, line306_eq, line307_eq, line308_eq, line309_eq]
end Stage8Universal.D512
