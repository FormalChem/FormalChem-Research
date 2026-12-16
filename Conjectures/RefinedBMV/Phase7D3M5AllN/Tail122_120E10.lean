import Tail122_120Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem done10 : Range (Done .c120 .r122 fmt recd lines exceptY) 10 11 :=
  finishRow [] (by decide +kernel) nilDone

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
