import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line390 : Int := lineData 390
theorem line390_eq : gramLine 1344 390 packedB = line390 := by decide +kernel
def line391 : Int := lineData 391
theorem line391_eq : gramLine 1344 391 packedB = line391 := by decide +kernel
def line392 : Int := lineData 392
theorem line392_eq : gramLine 1344 392 packedB = line392 := by decide +kernel
def line393 : Int := lineData 393
theorem line393_eq : gramLine 1344 393 packedB = line393 := by decide +kernel
def line394 : Int := lineData 394
theorem line394_eq : gramLine 1344 394 packedB = line394 := by decide +kernel
def linesBlock78 : List Int := [line390, line391, line392, line393, line394]
theorem linesBlock78_eq : ((List.range 5).map fun i => gramLine 1344 (390+i) packedB) = linesBlock78 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock78, line390_eq, line391_eq, line392_eq, line393_eq, line394_eq]
end Stage8Universal.D512
