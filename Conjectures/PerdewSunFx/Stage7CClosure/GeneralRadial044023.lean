import Stage7CClosure.GeneralWindows044000
import Stage7CClosure.GeneralWindows044001
import Stage7CClosure.GeneralWindows044002
import Stage7CClosure.GeneralWindows044003

namespace Stage7C.General
open Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part044_0092 : Part table044 := (2908050752, 84674451348771723619662788, 771, .inr (window044_003, 84331))

theorem part044_0092_ok : check table044 2260221020206933022868621815185408 2665869212279966431347566840905728 2572506432 5306611434676430198 part044_0092 = true := by
  decide +kernel

def part044_0093 : Part table044 := (4921316672, 8351123135217312848461040, 923, .inr (window044_003, 84331))

theorem part044_0093_ok : check table044 2260221020206933022868621815185408 2665869212279966431347566840905728 4250228032 8767433459722997589 part044_0093 = true := by
  decide +kernel

end Stage7C.General
