import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 717
theorem moment717_fast : wMomentFast 512 1344 3328 64 717 gramLines = moment717 := by decide +kernel
momentDef 718
theorem moment718_fast : wMomentFast 512 1344 3328 64 718 gramLines = moment718 := by decide +kernel
noncomputable def momentsBlock287 : List Int := [moment717, moment718]
theorem momentsBlock287_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (717+i) gramLines) = momentsBlock287 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock287, moment717_fast, moment718_fast]
end Stage8Universal.D512
