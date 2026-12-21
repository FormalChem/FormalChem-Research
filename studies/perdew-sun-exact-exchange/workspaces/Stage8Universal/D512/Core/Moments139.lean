import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 550
theorem moment550_fast : wMomentFast 512 1344 3328 64 550 gramLines = moment550 := by decide +kernel
momentDef 551
theorem moment551_fast : wMomentFast 512 1344 3328 64 551 gramLines = moment551 := by decide +kernel
noncomputable def momentsBlock139 : List Int := [moment550, moment551]
theorem momentsBlock139_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (550+i) gramLines) = momentsBlock139 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock139, moment550_fast, moment551_fast]
end Stage8Universal.D512
