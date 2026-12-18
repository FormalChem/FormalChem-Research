import Stage7CClosure.SignBasis046
import Stage7CClosure.SignColumns074000
import Stage7CClosure.SignWindows074000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job074_0012 : Job table074 :=
  ⟨radial0278, some columns074_000, values074% radial0278, 0, (0,0,1), 74239512150088367081607088708455, 998, [(slice074_000_0, true)]⟩
theorem ok074_0012 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0012 = true := by decide +kernel

def job074_0013 : Job table074 :=
  ⟨radial0279, some columns074_000, values074% radial0279, 0, (0,0,1), 44693032186319119817581636285086, 1007, [(slice074_000_0, true)]⟩
theorem ok074_0013 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0013 = true := by decide +kernel


end Stage7C.Sign
