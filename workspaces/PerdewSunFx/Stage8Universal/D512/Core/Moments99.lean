import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 470
theorem moment470_fast : wMomentFast 512 1344 3328 64 470 gramLines = moment470 := by decide +kernel
momentDef 471
theorem moment471_fast : wMomentFast 512 1344 3328 64 471 gramLines = moment471 := by decide +kernel
noncomputable def momentsBlock99 : List Int := [moment470, moment471]
theorem momentsBlock99_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (470+i) gramLines) = momentsBlock99 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock99, moment470_fast, moment471_fast]
end Stage8Universal.D512
