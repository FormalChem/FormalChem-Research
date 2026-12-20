import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 480
theorem moment480_fast : wMomentFast 512 1344 3328 64 480 gramLines = moment480 := by decide +kernel
momentDef 481
theorem moment481_fast : wMomentFast 512 1344 3328 64 481 gramLines = moment481 := by decide +kernel
noncomputable def momentsBlock104 : List Int := [moment480, moment481]
theorem momentsBlock104_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (480+i) gramLines) = momentsBlock104 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock104, moment480_fast, moment481_fast]
end Stage8Universal.D512
