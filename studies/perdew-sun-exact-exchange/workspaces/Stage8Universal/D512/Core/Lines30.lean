import Stage8Universal.D512.Core.LineData
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def line150 : Int := lineData 150
theorem line150_eq : gramLine 1344 150 packedB = line150 := by decide +kernel
def line151 : Int := lineData 151
theorem line151_eq : gramLine 1344 151 packedB = line151 := by decide +kernel
def line152 : Int := lineData 152
theorem line152_eq : gramLine 1344 152 packedB = line152 := by decide +kernel
def line153 : Int := lineData 153
theorem line153_eq : gramLine 1344 153 packedB = line153 := by decide +kernel
def line154 : Int := lineData 154
theorem line154_eq : gramLine 1344 154 packedB = line154 := by decide +kernel
def linesBlock30 : List Int := [line150, line151, line152, line153, line154]
theorem linesBlock30_eq : ((List.range 5).map fun i => gramLine 1344 (150+i) packedB) = linesBlock30 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, linesBlock30, line150_eq, line151_eq, line152_eq, line153_eq, line154_eq]
end Stage8Universal.D512
