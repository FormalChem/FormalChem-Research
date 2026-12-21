import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 152
theorem moment152_fast : wMomentFast 512 1344 3328 64 152 gramLines = moment152 := by decide +kernel
momentDef 153
theorem moment153_fast : wMomentFast 512 1344 3328 64 153 gramLines = moment153 := by decide +kernel
momentDef 154
theorem moment154_fast : wMomentFast 512 1344 3328 64 154 gramLines = moment154 := by decide +kernel
momentDef 155
theorem moment155_fast : wMomentFast 512 1344 3328 64 155 gramLines = moment155 := by decide +kernel
momentDef 156
theorem moment156_fast : wMomentFast 512 1344 3328 64 156 gramLines = moment156 := by decide +kernel
momentDef 157
theorem moment157_fast : wMomentFast 512 1344 3328 64 157 gramLines = moment157 := by decide +kernel
momentDef 158
theorem moment158_fast : wMomentFast 512 1344 3328 64 158 gramLines = moment158 := by decide +kernel
momentDef 159
theorem moment159_fast : wMomentFast 512 1344 3328 64 159 gramLines = moment159 := by decide +kernel
noncomputable def momentsBlock11 : List Int := [moment152, moment153, moment154, moment155, moment156, moment157, moment158, moment159]
theorem momentsBlock11_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (152+i) gramLines) = momentsBlock11 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock11, moment152_fast, moment153_fast, moment154_fast, moment155_fast, moment156_fast, moment157_fast, moment158_fast, moment159_fast]
end Stage8Universal.D512
