import Tail212_120Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem done4 : Range (Done .c120 .r212 fmt recd lines exceptY) 4 5 :=
  finishRow [] (by decide +kernel) nilDone

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
