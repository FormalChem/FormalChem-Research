import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 615
theorem moment615_fast : wMomentFast 512 1344 3328 64 615 gramLines = moment615 := by decide +kernel
noncomputable def momentsBlock191 : List Int := [moment615]
theorem momentsBlock191_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (615+i) gramLines) = momentsBlock191 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock191, moment615_fast]
end Stage8Universal.D512
