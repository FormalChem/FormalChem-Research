import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line400 : Int := lineData 400
theorem line400_eq : gramLine 1344 400 packedB = line400 := by decide +kernel
def line401 : Int := lineData 401
theorem line401_eq : gramLine 1344 401 packedB = line401 := by decide +kernel
def line402 : Int := lineData 402
theorem line402_eq : gramLine 1344 402 packedB = line402 := by decide +kernel
def line403 : Int := lineData 403
theorem line403_eq : gramLine 1344 403 packedB = line403 := by decide +kernel
def line404 : Int := lineData 404
theorem line404_eq : gramLine 1344 404 packedB = line404 := by decide +kernel
def linesBlock80 : List Int := [line400, line401, line402, line403, line404]
theorem linesBlock80_eq : ((List.range 5).map fun i => gramLine 1344 (400+i) packedB) = linesBlock80 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock80, line400_eq, line401_eq, line402_eq, line403_eq, line404_eq]
end Stage8Universal.D512
