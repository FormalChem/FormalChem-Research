import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line220 : Int := lineData 220
theorem line220_eq : gramLine 1344 220 packedB = line220 := by decide +kernel
def line221 : Int := lineData 221
theorem line221_eq : gramLine 1344 221 packedB = line221 := by decide +kernel
def line222 : Int := lineData 222
theorem line222_eq : gramLine 1344 222 packedB = line222 := by decide +kernel
def line223 : Int := lineData 223
theorem line223_eq : gramLine 1344 223 packedB = line223 := by decide +kernel
def line224 : Int := lineData 224
theorem line224_eq : gramLine 1344 224 packedB = line224 := by decide +kernel
def linesBlock44 : List Int := [line220, line221, line222, line223, line224]
theorem linesBlock44_eq : ((List.range 5).map fun i => gramLine 1344 (220+i) packedB) = linesBlock44 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock44, line220_eq, line221_eq, line222_eq, line223_eq, line224_eq]
end Stage8Universal.D512
