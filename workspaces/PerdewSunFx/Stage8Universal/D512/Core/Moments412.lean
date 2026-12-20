import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 967
theorem moment967_fast : wMomentFast 512 1344 3328 64 967 gramLines = moment967 := by decide +kernel
momentDef 968
theorem moment968_fast : wMomentFast 512 1344 3328 64 968 gramLines = moment968 := by decide +kernel
noncomputable def momentsBlock412 : List Int := [moment967, moment968]
theorem momentsBlock412_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (967+i) gramLines) = momentsBlock412 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock412, moment967_fast, moment968_fast]
end Stage8Universal.D512
