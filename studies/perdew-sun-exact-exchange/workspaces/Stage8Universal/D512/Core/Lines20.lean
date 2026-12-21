import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line100 : Int := lineData 100
theorem line100_eq : gramLine 1344 100 packedB = line100 := by decide +kernel
def line101 : Int := lineData 101
theorem line101_eq : gramLine 1344 101 packedB = line101 := by decide +kernel
def line102 : Int := lineData 102
theorem line102_eq : gramLine 1344 102 packedB = line102 := by decide +kernel
def line103 : Int := lineData 103
theorem line103_eq : gramLine 1344 103 packedB = line103 := by decide +kernel
def line104 : Int := lineData 104
theorem line104_eq : gramLine 1344 104 packedB = line104 := by decide +kernel
def linesBlock20 : List Int := [line100, line101, line102, line103, line104]
theorem linesBlock20_eq : ((List.range 5).map fun i => gramLine 1344 (100+i) packedB) = linesBlock20 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock20, line100_eq, line101_eq, line102_eq, line103_eq, line104_eq]
end Stage8Universal.D512
