import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line135 : Int := lineData 135
theorem line135_eq : gramLine 1344 135 packedB = line135 := by decide +kernel
def line136 : Int := lineData 136
theorem line136_eq : gramLine 1344 136 packedB = line136 := by decide +kernel
def line137 : Int := lineData 137
theorem line137_eq : gramLine 1344 137 packedB = line137 := by decide +kernel
def line138 : Int := lineData 138
theorem line138_eq : gramLine 1344 138 packedB = line138 := by decide +kernel
def line139 : Int := lineData 139
theorem line139_eq : gramLine 1344 139 packedB = line139 := by decide +kernel
def linesBlock27 : List Int := [line135, line136, line137, line138, line139]
theorem linesBlock27_eq : ((List.range 5).map fun i => gramLine 1344 (135+i) packedB) = linesBlock27 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock27, line135_eq, line136_eq, line137_eq, line138_eq, line139_eq]
end Stage8Universal.D512
