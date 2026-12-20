import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line335 : Int := lineData 335
theorem line335_eq : gramLine 1344 335 packedB = line335 := by decide +kernel
def line336 : Int := lineData 336
theorem line336_eq : gramLine 1344 336 packedB = line336 := by decide +kernel
def line337 : Int := lineData 337
theorem line337_eq : gramLine 1344 337 packedB = line337 := by decide +kernel
def line338 : Int := lineData 338
theorem line338_eq : gramLine 1344 338 packedB = line338 := by decide +kernel
def line339 : Int := lineData 339
theorem line339_eq : gramLine 1344 339 packedB = line339 := by decide +kernel
def linesBlock67 : List Int := [line335, line336, line337, line338, line339]
theorem linesBlock67_eq : ((List.range 5).map fun i => gramLine 1344 (335+i) packedB) = linesBlock67 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock67, line335_eq, line336_eq, line337_eq, line338_eq, line339_eq]
end Stage8Universal.D512
