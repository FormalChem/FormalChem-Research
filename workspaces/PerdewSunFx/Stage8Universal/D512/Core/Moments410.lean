import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 963
theorem moment963_fast : wMomentFast 512 1344 3328 64 963 gramLines = moment963 := by decide +kernel
momentDef 964
theorem moment964_fast : wMomentFast 512 1344 3328 64 964 gramLines = moment964 := by decide +kernel
noncomputable def momentsBlock410 : List Int := [moment963, moment964]
theorem momentsBlock410_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (963+i) gramLines) = momentsBlock410 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock410, moment963_fast, moment964_fast]
end Stage8Universal.D512
