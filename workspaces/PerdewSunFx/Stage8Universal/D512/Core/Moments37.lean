import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 308
theorem moment308_fast : wMomentFast 512 1344 3328 64 308 gramLines = moment308 := by decide +kernel
momentDef 309
theorem moment309_fast : wMomentFast 512 1344 3328 64 309 gramLines = moment309 := by decide +kernel
momentDef 310
theorem moment310_fast : wMomentFast 512 1344 3328 64 310 gramLines = moment310 := by decide +kernel
momentDef 311
theorem moment311_fast : wMomentFast 512 1344 3328 64 311 gramLines = moment311 := by decide +kernel
noncomputable def momentsBlock37 : List Int := [moment308, moment309, moment310, moment311]
theorem momentsBlock37_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (308+i) gramLines) = momentsBlock37 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock37, moment308_fast, moment309_fast, moment310_fast, moment311_fast]
end Stage8Universal.D512
