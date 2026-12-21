import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 977
theorem moment977_fast : wMomentFast 512 1344 3328 64 977 gramLines = moment977 := by decide +kernel
momentDef 978
theorem moment978_fast : wMomentFast 512 1344 3328 64 978 gramLines = moment978 := by decide +kernel
noncomputable def momentsBlock417 : List Int := [moment977, moment978]
theorem momentsBlock417_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (977+i) gramLines) = momentsBlock417 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock417, moment977_fast, moment978_fast]
end Stage8Universal.D512
