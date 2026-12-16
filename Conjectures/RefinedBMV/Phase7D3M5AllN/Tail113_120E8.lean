import Tail113_120Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem done8 : Range (Done .c120 .r113 fmt recd lines exceptY) 8 9 :=
  finishRow [] (by decide +kernel) nilDone

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
