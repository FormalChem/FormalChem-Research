import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 568
theorem moment568_fast : wMomentFast 512 1344 3328 64 568 gramLines = moment568 := by decide +kernel
momentDef 569
theorem moment569_fast : wMomentFast 512 1344 3328 64 569 gramLines = moment569 := by decide +kernel
noncomputable def momentsBlock148 : List Int := [moment568, moment569]
theorem momentsBlock148_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (568+i) gramLines) = momentsBlock148 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock148, moment568_fast, moment569_fast]
end Stage8Universal.D512
