import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 723
theorem moment723_fast : wMomentFast 512 1344 3328 64 723 gramLines = moment723 := by decide +kernel
momentDef 724
theorem moment724_fast : wMomentFast 512 1344 3328 64 724 gramLines = moment724 := by decide +kernel
noncomputable def momentsBlock290 : List Int := [moment723, moment724]
theorem momentsBlock290_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (723+i) gramLines) = momentsBlock290 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock290, moment723_fast, moment724_fast]
end Stage8Universal.D512
