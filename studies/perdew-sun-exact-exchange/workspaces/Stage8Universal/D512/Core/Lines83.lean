import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line415 : Int := lineData 415
theorem line415_eq : gramLine 1344 415 packedB = line415 := by decide +kernel
def line416 : Int := lineData 416
theorem line416_eq : gramLine 1344 416 packedB = line416 := by decide +kernel
def line417 : Int := lineData 417
theorem line417_eq : gramLine 1344 417 packedB = line417 := by decide +kernel
def line418 : Int := lineData 418
theorem line418_eq : gramLine 1344 418 packedB = line418 := by decide +kernel
def line419 : Int := lineData 419
theorem line419_eq : gramLine 1344 419 packedB = line419 := by decide +kernel
def linesBlock83 : List Int := [line415, line416, line417, line418, line419]
theorem linesBlock83_eq : ((List.range 5).map fun i => gramLine 1344 (415+i) packedB) = linesBlock83 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock83, line415_eq, line416_eq, line417_eq, line418_eq, line419_eq]
end Stage8Universal.D512
