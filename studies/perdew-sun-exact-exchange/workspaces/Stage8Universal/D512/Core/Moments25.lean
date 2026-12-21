import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 260
theorem moment260_fast : wMomentFast 512 1344 3328 64 260 gramLines = moment260 := by decide +kernel
momentDef 261
theorem moment261_fast : wMomentFast 512 1344 3328 64 261 gramLines = moment261 := by decide +kernel
momentDef 262
theorem moment262_fast : wMomentFast 512 1344 3328 64 262 gramLines = moment262 := by decide +kernel
momentDef 263
theorem moment263_fast : wMomentFast 512 1344 3328 64 263 gramLines = moment263 := by decide +kernel
noncomputable def momentsBlock25 : List Int := [moment260, moment261, moment262, moment263]
theorem momentsBlock25_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (260+i) gramLines) = momentsBlock25 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock25, moment260_fast, moment261_fast, moment262_fast, moment263_fast]
end Stage8Universal.D512
