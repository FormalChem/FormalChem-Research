import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 400
theorem moment400_fast : wMomentFast 512 1344 3328 64 400 gramLines = moment400 := by decide +kernel
momentDef 401
theorem moment401_fast : wMomentFast 512 1344 3328 64 401 gramLines = moment401 := by decide +kernel
noncomputable def momentsBlock64 : List Int := [moment400, moment401]
theorem momentsBlock64_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (400+i) gramLines) = momentsBlock64 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock64, moment400_fast, moment401_fast]
end Stage8Universal.D512
