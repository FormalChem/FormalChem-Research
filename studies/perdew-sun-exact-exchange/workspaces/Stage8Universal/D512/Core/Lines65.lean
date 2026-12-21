import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line325 : Int := lineData 325
theorem line325_eq : gramLine 1344 325 packedB = line325 := by decide +kernel
def line326 : Int := lineData 326
theorem line326_eq : gramLine 1344 326 packedB = line326 := by decide +kernel
def line327 : Int := lineData 327
theorem line327_eq : gramLine 1344 327 packedB = line327 := by decide +kernel
def line328 : Int := lineData 328
theorem line328_eq : gramLine 1344 328 packedB = line328 := by decide +kernel
def line329 : Int := lineData 329
theorem line329_eq : gramLine 1344 329 packedB = line329 := by decide +kernel
def linesBlock65 : List Int := [line325, line326, line327, line328, line329]
theorem linesBlock65_eq : ((List.range 5).map fun i => gramLine 1344 (325+i) packedB) = linesBlock65 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock65, line325_eq, line326_eq, line327_eq, line328_eq, line329_eq]
end Stage8Universal.D512
