import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line370 : Int := lineData 370
theorem line370_eq : gramLine 1344 370 packedB = line370 := by decide +kernel
def line371 : Int := lineData 371
theorem line371_eq : gramLine 1344 371 packedB = line371 := by decide +kernel
def line372 : Int := lineData 372
theorem line372_eq : gramLine 1344 372 packedB = line372 := by decide +kernel
def line373 : Int := lineData 373
theorem line373_eq : gramLine 1344 373 packedB = line373 := by decide +kernel
def line374 : Int := lineData 374
theorem line374_eq : gramLine 1344 374 packedB = line374 := by decide +kernel
def linesBlock74 : List Int := [line370, line371, line372, line373, line374]
theorem linesBlock74_eq : ((List.range 5).map fun i => gramLine 1344 (370+i) packedB) = linesBlock74 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock74, line370_eq, line371_eq, line372_eq, line373_eq, line374_eq]
end Stage8Universal.D512
