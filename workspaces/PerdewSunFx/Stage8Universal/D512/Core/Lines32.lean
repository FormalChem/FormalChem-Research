import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line160 : Int := lineData 160
theorem line160_eq : gramLine 1344 160 packedB = line160 := by decide +kernel
def line161 : Int := lineData 161
theorem line161_eq : gramLine 1344 161 packedB = line161 := by decide +kernel
def line162 : Int := lineData 162
theorem line162_eq : gramLine 1344 162 packedB = line162 := by decide +kernel
def line163 : Int := lineData 163
theorem line163_eq : gramLine 1344 163 packedB = line163 := by decide +kernel
def line164 : Int := lineData 164
theorem line164_eq : gramLine 1344 164 packedB = line164 := by decide +kernel
def linesBlock32 : List Int := [line160, line161, line162, line163, line164]
theorem linesBlock32_eq : ((List.range 5).map fun i => gramLine 1344 (160+i) packedB) = linesBlock32 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock32, line160_eq, line161_eq, line162_eq, line163_eq, line164_eq]
end Stage8Universal.D512
