import Tail221_120Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem done9 : Range (Done .c120 .r221 fmt recd lines exceptY) 9 10 :=
  finishRow [] (by decide +kernel) nilDone

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
