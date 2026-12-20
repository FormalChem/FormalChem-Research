import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line80 : Int := lineData 80
theorem line80_eq : gramLine 1344 80 packedB = line80 := by decide +kernel
def line81 : Int := lineData 81
theorem line81_eq : gramLine 1344 81 packedB = line81 := by decide +kernel
def line82 : Int := lineData 82
theorem line82_eq : gramLine 1344 82 packedB = line82 := by decide +kernel
def line83 : Int := lineData 83
theorem line83_eq : gramLine 1344 83 packedB = line83 := by decide +kernel
def line84 : Int := lineData 84
theorem line84_eq : gramLine 1344 84 packedB = line84 := by decide +kernel
def linesBlock16 : List Int := [line80, line81, line82, line83, line84]
theorem linesBlock16_eq : ((List.range 5).map fun i => gramLine 1344 (80+i) packedB) = linesBlock16 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock16, line80_eq, line81_eq, line82_eq, line83_eq, line84_eq]
end Stage8Universal.D512
