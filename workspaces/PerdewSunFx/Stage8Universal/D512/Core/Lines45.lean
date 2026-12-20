import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line225 : Int := lineData 225
theorem line225_eq : gramLine 1344 225 packedB = line225 := by decide +kernel
def line226 : Int := lineData 226
theorem line226_eq : gramLine 1344 226 packedB = line226 := by decide +kernel
def line227 : Int := lineData 227
theorem line227_eq : gramLine 1344 227 packedB = line227 := by decide +kernel
def line228 : Int := lineData 228
theorem line228_eq : gramLine 1344 228 packedB = line228 := by decide +kernel
def line229 : Int := lineData 229
theorem line229_eq : gramLine 1344 229 packedB = line229 := by decide +kernel
def linesBlock45 : List Int := [line225, line226, line227, line228, line229]
theorem linesBlock45_eq : ((List.range 5).map fun i => gramLine 1344 (225+i) packedB) = linesBlock45 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock45, line225_eq, line226_eq, line227_eq, line228_eq, line229_eq]
end Stage8Universal.D512
