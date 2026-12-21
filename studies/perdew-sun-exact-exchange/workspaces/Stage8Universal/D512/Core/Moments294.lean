import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 731
theorem moment731_fast : wMomentFast 512 1344 3328 64 731 gramLines = moment731 := by decide +kernel
momentDef 732
theorem moment732_fast : wMomentFast 512 1344 3328 64 732 gramLines = moment732 := by decide +kernel
noncomputable def momentsBlock294 : List Int := [moment731, moment732]
theorem momentsBlock294_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (731+i) gramLines) = momentsBlock294 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock294, moment731_fast, moment732_fast]
end Stage8Universal.D512
