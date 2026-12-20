import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 887
theorem moment887_fast : wMomentFast 512 1344 3328 64 887 gramLines = moment887 := by decide +kernel
momentDef 888
theorem moment888_fast : wMomentFast 512 1344 3328 64 888 gramLines = moment888 := by decide +kernel
noncomputable def momentsBlock372 : List Int := [moment887, moment888]
theorem momentsBlock372_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (887+i) gramLines) = momentsBlock372 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock372, moment887_fast, moment888_fast]
end Stage8Universal.D512
