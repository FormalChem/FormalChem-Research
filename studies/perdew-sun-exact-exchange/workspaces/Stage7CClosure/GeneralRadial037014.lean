import Stage7CClosure.GeneralWindows037000
import Stage7CClosure.GeneralWindows037001
import Stage7CClosure.GeneralWindows037002
import Stage7CClosure.GeneralWindows037003

namespace Stage7C.General
open Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part037_0056 : Part table037 := (5592405312, 432424025708422649438237272, 431, .inr (window037_002, 80779))

theorem part037_0056_ok : check table037 617345842311147718528894461018112 718757890329406070648630717448192 4921316672 206865443060619264 part037_0056 = true := by
  decide +kernel

def part037_0057 : Part table037 := (6263493952, 406757174002130529916629063, 482, .inr (window037_002, 80779))

theorem part037_0057_ok : check table037 617345842311147718528894461018112 718757890329406070648630717448192 5592405312 235077262338210866 part037_0057 = true := by
  decide +kernel

end Stage7C.General
