import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line170 : Int := lineData 170
theorem line170_eq : gramLine 1344 170 packedB = line170 := by decide +kernel
def line171 : Int := lineData 171
theorem line171_eq : gramLine 1344 171 packedB = line171 := by decide +kernel
def line172 : Int := lineData 172
theorem line172_eq : gramLine 1344 172 packedB = line172 := by decide +kernel
def line173 : Int := lineData 173
theorem line173_eq : gramLine 1344 173 packedB = line173 := by decide +kernel
def line174 : Int := lineData 174
theorem line174_eq : gramLine 1344 174 packedB = line174 := by decide +kernel
def linesBlock34 : List Int := [line170, line171, line172, line173, line174]
theorem linesBlock34_eq : ((List.range 5).map fun i => gramLine 1344 (170+i) packedB) = linesBlock34 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock34, line170_eq, line171_eq, line172_eq, line173_eq, line174_eq]
end Stage8Universal.D512
