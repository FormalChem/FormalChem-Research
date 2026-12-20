import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 783
theorem moment783_fast : wMomentFast 512 1344 3328 64 783 gramLines = moment783 := by decide +kernel
momentDef 784
theorem moment784_fast : wMomentFast 512 1344 3328 64 784 gramLines = moment784 := by decide +kernel
noncomputable def momentsBlock320 : List Int := [moment783, moment784]
theorem momentsBlock320_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (783+i) gramLines) = momentsBlock320 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock320, moment783_fast, moment784_fast]
end Stage8Universal.D512
