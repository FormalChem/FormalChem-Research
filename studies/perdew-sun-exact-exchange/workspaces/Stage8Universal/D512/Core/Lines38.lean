import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line190 : Int := lineData 190
theorem line190_eq : gramLine 1344 190 packedB = line190 := by decide +kernel
def line191 : Int := lineData 191
theorem line191_eq : gramLine 1344 191 packedB = line191 := by decide +kernel
def line192 : Int := lineData 192
theorem line192_eq : gramLine 1344 192 packedB = line192 := by decide +kernel
def line193 : Int := lineData 193
theorem line193_eq : gramLine 1344 193 packedB = line193 := by decide +kernel
def line194 : Int := lineData 194
theorem line194_eq : gramLine 1344 194 packedB = line194 := by decide +kernel
def linesBlock38 : List Int := [line190, line191, line192, line193, line194]
theorem linesBlock38_eq : ((List.range 5).map fun i => gramLine 1344 (190+i) packedB) = linesBlock38 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock38, line190_eq, line191_eq, line192_eq, line193_eq, line194_eq]
end Stage8Universal.D512
