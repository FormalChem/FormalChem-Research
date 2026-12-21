import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 168
theorem moment168_fast : wMomentFast 512 1344 3328 64 168 gramLines = moment168 := by decide +kernel
momentDef 169
theorem moment169_fast : wMomentFast 512 1344 3328 64 169 gramLines = moment169 := by decide +kernel
momentDef 170
theorem moment170_fast : wMomentFast 512 1344 3328 64 170 gramLines = moment170 := by decide +kernel
momentDef 171
theorem moment171_fast : wMomentFast 512 1344 3328 64 171 gramLines = moment171 := by decide +kernel
momentDef 172
theorem moment172_fast : wMomentFast 512 1344 3328 64 172 gramLines = moment172 := by decide +kernel
momentDef 173
theorem moment173_fast : wMomentFast 512 1344 3328 64 173 gramLines = moment173 := by decide +kernel
momentDef 174
theorem moment174_fast : wMomentFast 512 1344 3328 64 174 gramLines = moment174 := by decide +kernel
momentDef 175
theorem moment175_fast : wMomentFast 512 1344 3328 64 175 gramLines = moment175 := by decide +kernel
noncomputable def momentsBlock13 : List Int := [moment168, moment169, moment170, moment171, moment172, moment173, moment174, moment175]
theorem momentsBlock13_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (168+i) gramLines) = momentsBlock13 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock13, moment168_fast, moment169_fast, moment170_fast, moment171_fast, moment172_fast, moment173_fast, moment174_fast, moment175_fast]
end Stage8Universal.D512
