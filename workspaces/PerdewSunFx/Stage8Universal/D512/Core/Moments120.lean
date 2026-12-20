import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 512
theorem moment512_fast : wMomentFast 512 1344 3328 64 512 gramLines = moment512 := by decide +kernel
momentDef 513
theorem moment513_fast : wMomentFast 512 1344 3328 64 513 gramLines = moment513 := by decide +kernel
noncomputable def momentsBlock120 : List Int := [moment512, moment513]
theorem momentsBlock120_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (512+i) gramLines) = momentsBlock120 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock120, moment512_fast, moment513_fast]
end Stage8Universal.D512
