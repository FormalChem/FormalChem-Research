import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 402
theorem moment402_fast : wMomentFast 512 1344 3328 64 402 gramLines = moment402 := by decide +kernel
momentDef 403
theorem moment403_fast : wMomentFast 512 1344 3328 64 403 gramLines = moment403 := by decide +kernel
noncomputable def momentsBlock65 : List Int := [moment402, moment403]
theorem momentsBlock65_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (402+i) gramLines) = momentsBlock65 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock65, moment402_fast, moment403_fast]
end Stage8Universal.D512
