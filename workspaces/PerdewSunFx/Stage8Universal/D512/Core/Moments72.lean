import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 416
theorem moment416_fast : wMomentFast 512 1344 3328 64 416 gramLines = moment416 := by decide +kernel
momentDef 417
theorem moment417_fast : wMomentFast 512 1344 3328 64 417 gramLines = moment417 := by decide +kernel
noncomputable def momentsBlock72 : List Int := [moment416, moment417]
theorem momentsBlock72_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (416+i) gramLines) = momentsBlock72 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock72, moment416_fast, moment417_fast]
end Stage8Universal.D512
