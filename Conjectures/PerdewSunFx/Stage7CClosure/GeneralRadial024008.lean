import Stage7CClosure.GeneralWindows024000
import Stage7CClosure.GeneralWindows024001
import Stage7CClosure.GeneralWindows024002

namespace Stage7C.General
open Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part024_0032 : Part table024 := (134567232, 24513179597889252313088266316, 30, .inr (window024_002, 79704))

theorem part024_0032_ok : check table024 58311927610498552468848347447296 64650180611639699476331863474176 134239552 4749241398414 part024_0032 = true := by
  decide +kernel

def part024_0033 : Part table024 := (139810112, 24350127058418562182340313035, 30, .inr (window024_002, 79704))

theorem part024_0033_ok : check table024 58311927610498552468848347447296 64650180611639699476331863474176 134567232 4760849881329 part024_0033 = true := by
  decide +kernel

end Stage7C.General
