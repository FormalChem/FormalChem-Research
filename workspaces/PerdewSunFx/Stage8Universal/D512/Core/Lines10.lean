import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line50 : Int := lineData 50
theorem line50_eq : gramLine 1344 50 packedB = line50 := by decide +kernel
def line51 : Int := lineData 51
theorem line51_eq : gramLine 1344 51 packedB = line51 := by decide +kernel
def line52 : Int := lineData 52
theorem line52_eq : gramLine 1344 52 packedB = line52 := by decide +kernel
def line53 : Int := lineData 53
theorem line53_eq : gramLine 1344 53 packedB = line53 := by decide +kernel
def line54 : Int := lineData 54
theorem line54_eq : gramLine 1344 54 packedB = line54 := by decide +kernel
def linesBlock10 : List Int := [line50, line51, line52, line53, line54]
theorem linesBlock10_eq : ((List.range 5).map fun i => gramLine 1344 (50+i) packedB) = linesBlock10 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock10, line50_eq, line51_eq, line52_eq, line53_eq, line54_eq]
end Stage8Universal.D512
