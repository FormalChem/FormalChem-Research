import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line125 : Int := lineData 125
theorem line125_eq : gramLine 1344 125 packedB = line125 := by decide +kernel
def line126 : Int := lineData 126
theorem line126_eq : gramLine 1344 126 packedB = line126 := by decide +kernel
def line127 : Int := lineData 127
theorem line127_eq : gramLine 1344 127 packedB = line127 := by decide +kernel
def line128 : Int := lineData 128
theorem line128_eq : gramLine 1344 128 packedB = line128 := by decide +kernel
def line129 : Int := lineData 129
theorem line129_eq : gramLine 1344 129 packedB = line129 := by decide +kernel
def linesBlock25 : List Int := [line125, line126, line127, line128, line129]
theorem linesBlock25_eq : ((List.range 5).map fun i => gramLine 1344 (125+i) packedB) = linesBlock25 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock25, line125_eq, line126_eq, line127_eq, line128_eq, line129_eq]
end Stage8Universal.D512
