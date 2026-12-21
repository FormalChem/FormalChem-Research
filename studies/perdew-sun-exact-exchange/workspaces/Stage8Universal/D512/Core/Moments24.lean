import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 256
theorem moment256_fast : wMomentFast 512 1344 3328 64 256 gramLines = moment256 := by decide +kernel
momentDef 257
theorem moment257_fast : wMomentFast 512 1344 3328 64 257 gramLines = moment257 := by decide +kernel
momentDef 258
theorem moment258_fast : wMomentFast 512 1344 3328 64 258 gramLines = moment258 := by decide +kernel
momentDef 259
theorem moment259_fast : wMomentFast 512 1344 3328 64 259 gramLines = moment259 := by decide +kernel
noncomputable def momentsBlock24 : List Int := [moment256, moment257, moment258, moment259]
theorem momentsBlock24_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (256+i) gramLines) = momentsBlock24 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock24, moment256_fast, moment257_fast, moment258_fast, moment259_fast]
end Stage8Universal.D512
