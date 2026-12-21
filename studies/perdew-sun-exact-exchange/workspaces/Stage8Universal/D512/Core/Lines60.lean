import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line300 : Int := lineData 300
theorem line300_eq : gramLine 1344 300 packedB = line300 := by decide +kernel
def line301 : Int := lineData 301
theorem line301_eq : gramLine 1344 301 packedB = line301 := by decide +kernel
def line302 : Int := lineData 302
theorem line302_eq : gramLine 1344 302 packedB = line302 := by decide +kernel
def line303 : Int := lineData 303
theorem line303_eq : gramLine 1344 303 packedB = line303 := by decide +kernel
def line304 : Int := lineData 304
theorem line304_eq : gramLine 1344 304 packedB = line304 := by decide +kernel
def linesBlock60 : List Int := [line300, line301, line302, line303, line304]
theorem linesBlock60_eq : ((List.range 5).map fun i => gramLine 1344 (300+i) packedB) = linesBlock60 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock60, line300_eq, line301_eq, line302_eq, line303_eq, line304_eq]
end Stage8Universal.D512
