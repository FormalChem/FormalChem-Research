import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 506
theorem moment506_fast : wMomentFast 512 1344 3328 64 506 gramLines = moment506 := by decide +kernel
momentDef 507
theorem moment507_fast : wMomentFast 512 1344 3328 64 507 gramLines = moment507 := by decide +kernel
noncomputable def momentsBlock117 : List Int := [moment506, moment507]
theorem momentsBlock117_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (506+i) gramLines) = momentsBlock117 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock117, moment506_fast, moment507_fast]
end Stage8Universal.D512
