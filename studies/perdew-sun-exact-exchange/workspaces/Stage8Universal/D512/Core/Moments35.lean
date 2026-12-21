import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 300
theorem moment300_fast : wMomentFast 512 1344 3328 64 300 gramLines = moment300 := by decide +kernel
momentDef 301
theorem moment301_fast : wMomentFast 512 1344 3328 64 301 gramLines = moment301 := by decide +kernel
momentDef 302
theorem moment302_fast : wMomentFast 512 1344 3328 64 302 gramLines = moment302 := by decide +kernel
momentDef 303
theorem moment303_fast : wMomentFast 512 1344 3328 64 303 gramLines = moment303 := by decide +kernel
noncomputable def momentsBlock35 : List Int := [moment300, moment301, moment302, moment303]
theorem momentsBlock35_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (300+i) gramLines) = momentsBlock35 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock35, moment300_fast, moment301_fast, moment302_fast, moment303_fast]
end Stage8Universal.D512
