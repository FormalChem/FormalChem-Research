import Stage7CClosure.GeneralWindows046000
import Stage7CClosure.GeneralWindows046001

namespace Stage7C.General
open Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part046_0104 : Part table046 := (307582272, 1432430457199981098203464448, 204, .inr (window046_002, 87338))

theorem part046_0104_ok : check table046 3314906319596819884913878882058240 4126202703742886701871768933498880 265639232 1716615061376089070 part046_0104 = true := by
  decide +kernel

end Stage7C.General
