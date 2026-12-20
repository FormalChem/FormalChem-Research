import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line90 : Int := lineData 90
theorem line90_eq : gramLine 1344 90 packedB = line90 := by decide +kernel
def line91 : Int := lineData 91
theorem line91_eq : gramLine 1344 91 packedB = line91 := by decide +kernel
def line92 : Int := lineData 92
theorem line92_eq : gramLine 1344 92 packedB = line92 := by decide +kernel
def line93 : Int := lineData 93
theorem line93_eq : gramLine 1344 93 packedB = line93 := by decide +kernel
def line94 : Int := lineData 94
theorem line94_eq : gramLine 1344 94 packedB = line94 := by decide +kernel
def linesBlock18 : List Int := [line90, line91, line92, line93, line94]
theorem linesBlock18_eq : ((List.range 5).map fun i => gramLine 1344 (90+i) packedB) = linesBlock18 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock18, line90_eq, line91_eq, line92_eq, line93_eq, line94_eq]
end Stage8Universal.D512
