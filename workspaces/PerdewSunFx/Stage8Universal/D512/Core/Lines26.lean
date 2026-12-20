import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line130 : Int := lineData 130
theorem line130_eq : gramLine 1344 130 packedB = line130 := by decide +kernel
def line131 : Int := lineData 131
theorem line131_eq : gramLine 1344 131 packedB = line131 := by decide +kernel
def line132 : Int := lineData 132
theorem line132_eq : gramLine 1344 132 packedB = line132 := by decide +kernel
def line133 : Int := lineData 133
theorem line133_eq : gramLine 1344 133 packedB = line133 := by decide +kernel
def line134 : Int := lineData 134
theorem line134_eq : gramLine 1344 134 packedB = line134 := by decide +kernel
def linesBlock26 : List Int := [line130, line131, line132, line133, line134]
theorem linesBlock26_eq : ((List.range 5).map fun i => gramLine 1344 (130+i) packedB) = linesBlock26 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock26, line130_eq, line131_eq, line132_eq, line133_eq, line134_eq]
end Stage8Universal.D512
