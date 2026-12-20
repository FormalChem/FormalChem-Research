import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 276
theorem moment276_fast : wMomentFast 512 1344 3328 64 276 gramLines = moment276 := by decide +kernel
momentDef 277
theorem moment277_fast : wMomentFast 512 1344 3328 64 277 gramLines = moment277 := by decide +kernel
momentDef 278
theorem moment278_fast : wMomentFast 512 1344 3328 64 278 gramLines = moment278 := by decide +kernel
momentDef 279
theorem moment279_fast : wMomentFast 512 1344 3328 64 279 gramLines = moment279 := by decide +kernel
noncomputable def momentsBlock29 : List Int := [moment276, moment277, moment278, moment279]
theorem momentsBlock29_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (276+i) gramLines) = momentsBlock29 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock29, moment276_fast, moment277_fast, moment278_fast, moment279_fast]
end Stage8Universal.D512
