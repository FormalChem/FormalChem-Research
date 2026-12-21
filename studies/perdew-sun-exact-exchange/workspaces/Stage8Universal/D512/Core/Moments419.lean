import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 981
theorem moment981_fast : wMomentFast 512 1344 3328 64 981 gramLines = moment981 := by decide +kernel
momentDef 982
theorem moment982_fast : wMomentFast 512 1344 3328 64 982 gramLines = moment982 := by decide +kernel
noncomputable def momentsBlock419 : List Int := [moment981, moment982]
theorem momentsBlock419_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (981+i) gramLines) = momentsBlock419 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock419, moment981_fast, moment982_fast]
end Stage8Universal.D512
