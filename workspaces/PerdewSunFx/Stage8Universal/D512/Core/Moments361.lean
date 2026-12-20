import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 865
theorem moment865_fast : wMomentFast 512 1344 3328 64 865 gramLines = moment865 := by decide +kernel
momentDef 866
theorem moment866_fast : wMomentFast 512 1344 3328 64 866 gramLines = moment866 := by decide +kernel
noncomputable def momentsBlock361 : List Int := [moment865, moment866]
theorem momentsBlock361_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (865+i) gramLines) = momentsBlock361 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock361, moment865_fast, moment866_fast]
end Stage8Universal.D512
