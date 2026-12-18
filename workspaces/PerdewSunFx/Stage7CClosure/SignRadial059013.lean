import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns059000
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0078 : Job table059 :=
  ⟨Adaptive.basis0220, some columns059_000, values059% Adaptive.basis0220, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice059_000_0, false)]⟩
theorem ok059_0078 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0078 = true := by decide +kernel

def job059_0079 : Job table059 :=
  ⟨Adaptive.basis0128, some columns059_000, values059% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice059_000_0, false)]⟩
theorem ok059_0079 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0079 = true := by decide +kernel

def job059_0080 : Job table059 :=
  ⟨Adaptive.basis0129, some columns059_000, values059% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice059_000_0, false)]⟩
theorem ok059_0080 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0080 = true := by decide +kernel

def job059_0081 : Job table059 :=
  ⟨Adaptive.basis0344, some columns059_000, values059% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice059_000_0, false)]⟩
theorem ok059_0081 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0081 = true := by decide +kernel

def job059_0082 : Job table059 :=
  ⟨Adaptive.basis0221, some columns059_000, values059% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice059_000_0, false)]⟩
theorem ok059_0082 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0082 = true := by decide +kernel

def job059_0083 : Job table059 :=
  ⟨Adaptive.basis0345, some columns059_000, values059% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice059_000_0, false)]⟩
theorem ok059_0083 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0083 = true := by decide +kernel


end Stage7C.Sign
