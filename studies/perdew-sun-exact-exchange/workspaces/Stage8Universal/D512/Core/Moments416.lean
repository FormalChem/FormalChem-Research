import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 975
theorem moment975_fast : wMomentFast 512 1344 3328 64 975 gramLines = moment975 := by decide +kernel
momentDef 976
theorem moment976_fast : wMomentFast 512 1344 3328 64 976 gramLines = moment976 := by decide +kernel
noncomputable def momentsBlock416 : List Int := [moment975, moment976]
theorem momentsBlock416_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (975+i) gramLines) = momentsBlock416 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock416, moment975_fast, moment976_fast]
end Stage8Universal.D512
