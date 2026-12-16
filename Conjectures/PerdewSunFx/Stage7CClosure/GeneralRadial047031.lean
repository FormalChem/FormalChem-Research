import Stage7CClosure.GeneralWindows047000
import Stage7CClosure.GeneralWindows047001
import Stage7CClosure.GeneralWindows047002
import Stage7CClosure.GeneralWindows047003
import Stage7CClosure.GeneralWindows047004

namespace Stage7C.General
open Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part047_0124 : Part table047 := (2236962112, 31427164749544607791418900, 888, .inr (window047_005, 89135))

theorem part047_0124_ok : check table047 4126202703742886701871768933498880 4937499087888953518829658984939520 1901417792 23858838528387872697 part047_0124 = true := by
  decide +kernel

def part047_0125 : Part table047 := (4921316672, 1245766614239033159581696, 1063, .inr (window047_005, 89135))

theorem part047_0125_ok : check table047 4126202703742886701871768933498880 4937499087888953518829658984939520 4250228032 53339414269008190391 part047_0125 = true := by
  decide +kernel

end Stage7C.General
