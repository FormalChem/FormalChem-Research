import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 953
theorem moment953_fast : wMomentFast 512 1344 3328 64 953 gramLines = moment953 := by decide +kernel
momentDef 954
theorem moment954_fast : wMomentFast 512 1344 3328 64 954 gramLines = moment954 := by decide +kernel
noncomputable def momentsBlock405 : List Int := [moment953, moment954]
theorem momentsBlock405_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (953+i) gramLines) = momentsBlock405 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock405, moment953_fast, moment954_fast]
end Stage8Universal.D512
