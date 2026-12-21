import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line250 : Int := lineData 250
theorem line250_eq : gramLine 1344 250 packedB = line250 := by decide +kernel
def line251 : Int := lineData 251
theorem line251_eq : gramLine 1344 251 packedB = line251 := by decide +kernel
def line252 : Int := lineData 252
theorem line252_eq : gramLine 1344 252 packedB = line252 := by decide +kernel
def line253 : Int := lineData 253
theorem line253_eq : gramLine 1344 253 packedB = line253 := by decide +kernel
def line254 : Int := lineData 254
theorem line254_eq : gramLine 1344 254 packedB = line254 := by decide +kernel
def linesBlock50 : List Int := [line250, line251, line252, line253, line254]
theorem linesBlock50_eq : ((List.range 5).map fun i => gramLine 1344 (250+i) packedB) = linesBlock50 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock50, line250_eq, line251_eq, line252_eq, line253_eq, line254_eq]
end Stage8Universal.D512
