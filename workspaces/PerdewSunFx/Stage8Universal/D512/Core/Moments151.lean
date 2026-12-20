import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 574
theorem moment574_fast : wMomentFast 512 1344 3328 64 574 gramLines = moment574 := by decide +kernel
momentDef 575
theorem moment575_fast : wMomentFast 512 1344 3328 64 575 gramLines = moment575 := by decide +kernel
noncomputable def momentsBlock151 : List Int := [moment574, moment575]
theorem momentsBlock151_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (574+i) gramLines) = momentsBlock151 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock151, moment574_fast, moment575_fast]
end Stage8Universal.D512
