import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 536
theorem moment536_fast : wMomentFast 512 1344 3328 64 536 gramLines = moment536 := by decide +kernel
momentDef 537
theorem moment537_fast : wMomentFast 512 1344 3328 64 537 gramLines = moment537 := by decide +kernel
noncomputable def momentsBlock132 : List Int := [moment536, moment537]
theorem momentsBlock132_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (536+i) gramLines) = momentsBlock132 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock132, moment536_fast, moment537_fast]
end Stage8Universal.D512
