import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line280 : Int := lineData 280
theorem line280_eq : gramLine 1344 280 packedB = line280 := by decide +kernel
def line281 : Int := lineData 281
theorem line281_eq : gramLine 1344 281 packedB = line281 := by decide +kernel
def line282 : Int := lineData 282
theorem line282_eq : gramLine 1344 282 packedB = line282 := by decide +kernel
def line283 : Int := lineData 283
theorem line283_eq : gramLine 1344 283 packedB = line283 := by decide +kernel
def line284 : Int := lineData 284
theorem line284_eq : gramLine 1344 284 packedB = line284 := by decide +kernel
def linesBlock56 : List Int := [line280, line281, line282, line283, line284]
theorem linesBlock56_eq : ((List.range 5).map fun i => gramLine 1344 (280+i) packedB) = linesBlock56 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock56, line280_eq, line281_eq, line282_eq, line283_eq, line284_eq]
end Stage8Universal.D512
