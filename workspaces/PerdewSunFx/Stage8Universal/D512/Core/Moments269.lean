import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 693
theorem moment693_fast : wMomentFast 512 1344 3328 64 693 gramLines = moment693 := by decide +kernel
noncomputable def momentsBlock269 : List Int := [moment693]
theorem momentsBlock269_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (693+i) gramLines) = momentsBlock269 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock269, moment693_fast]
end Stage8Universal.D512
