import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 813
theorem moment813_fast : wMomentFast 512 1344 3328 64 813 gramLines = moment813 := by decide +kernel
momentDef 814
theorem moment814_fast : wMomentFast 512 1344 3328 64 814 gramLines = moment814 := by decide +kernel
noncomputable def momentsBlock335 : List Int := [moment813, moment814]
theorem momentsBlock335_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (813+i) gramLines) = momentsBlock335 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock335, moment813_fast, moment814_fast]
end Stage8Universal.D512
