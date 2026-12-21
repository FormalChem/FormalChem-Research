import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 923
theorem moment923_fast : wMomentFast 512 1344 3328 64 923 gramLines = moment923 := by decide +kernel
momentDef 924
theorem moment924_fast : wMomentFast 512 1344 3328 64 924 gramLines = moment924 := by decide +kernel
noncomputable def momentsBlock390 : List Int := [moment923, moment924]
theorem momentsBlock390_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (923+i) gramLines) = momentsBlock390 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock390, moment923_fast, moment924_fast]
end Stage8Universal.D512
