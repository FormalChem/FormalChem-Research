import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line260 : Int := lineData 260
theorem line260_eq : gramLine 1344 260 packedB = line260 := by decide +kernel
def line261 : Int := lineData 261
theorem line261_eq : gramLine 1344 261 packedB = line261 := by decide +kernel
def line262 : Int := lineData 262
theorem line262_eq : gramLine 1344 262 packedB = line262 := by decide +kernel
def line263 : Int := lineData 263
theorem line263_eq : gramLine 1344 263 packedB = line263 := by decide +kernel
def line264 : Int := lineData 264
theorem line264_eq : gramLine 1344 264 packedB = line264 := by decide +kernel
def linesBlock52 : List Int := [line260, line261, line262, line263, line264]
theorem linesBlock52_eq : ((List.range 5).map fun i => gramLine 1344 (260+i) packedB) = linesBlock52 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock52, line260_eq, line261_eq, line262_eq, line263_eq, line264_eq]
end Stage8Universal.D512
