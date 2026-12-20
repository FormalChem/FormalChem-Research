import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 885
theorem moment885_fast : wMomentFast 512 1344 3328 64 885 gramLines = moment885 := by decide +kernel
momentDef 886
theorem moment886_fast : wMomentFast 512 1344 3328 64 886 gramLines = moment886 := by decide +kernel
noncomputable def momentsBlock371 : List Int := [moment885, moment886]
theorem momentsBlock371_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (885+i) gramLines) = momentsBlock371 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock371, moment885_fast, moment886_fast]
end Stage8Universal.D512
