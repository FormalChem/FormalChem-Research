import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 933
theorem moment933_fast : wMomentFast 512 1344 3328 64 933 gramLines = moment933 := by decide +kernel
momentDef 934
theorem moment934_fast : wMomentFast 512 1344 3328 64 934 gramLines = moment934 := by decide +kernel
noncomputable def momentsBlock395 : List Int := [moment933, moment934]
theorem momentsBlock395_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (933+i) gramLines) = momentsBlock395 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock395, moment933_fast, moment934_fast]
end Stage8Universal.D512
