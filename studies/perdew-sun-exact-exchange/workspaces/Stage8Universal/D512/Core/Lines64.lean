import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line320 : Int := lineData 320
theorem line320_eq : gramLine 1344 320 packedB = line320 := by decide +kernel
def line321 : Int := lineData 321
theorem line321_eq : gramLine 1344 321 packedB = line321 := by decide +kernel
def line322 : Int := lineData 322
theorem line322_eq : gramLine 1344 322 packedB = line322 := by decide +kernel
def line323 : Int := lineData 323
theorem line323_eq : gramLine 1344 323 packedB = line323 := by decide +kernel
def line324 : Int := lineData 324
theorem line324_eq : gramLine 1344 324 packedB = line324 := by decide +kernel
def linesBlock64 : List Int := [line320, line321, line322, line323, line324]
theorem linesBlock64_eq : ((List.range 5).map fun i => gramLine 1344 (320+i) packedB) = linesBlock64 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock64, line320_eq, line321_eq, line322_eq, line323_eq, line324_eq]
end Stage8Universal.D512
