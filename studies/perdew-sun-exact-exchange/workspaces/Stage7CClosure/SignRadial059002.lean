import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns059000
import Stage7CClosure.SignColumns059001
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0012 : Job table059 :=
  ⟨radial0000, some columns059_001, values059% radial0000, 0, (0,0,1), 199823363016449361496235756293, 1435, [(slice059_000_0, false)]⟩
theorem ok059_0012 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0012 = true := by decide +kernel

def job059_0013 : Job table059 :=
  ⟨Adaptive.basis0010, some columns059_001, values059% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice059_000_0, false)]⟩
theorem ok059_0013 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0013 = true := by decide +kernel

def job059_0014 : Job table059 :=
  ⟨Adaptive.basis0011, some columns059_002, values059% Adaptive.basis0011, 0, (0,0,1), 547672155450647936192717759728, 1761, [(slice059_000_0, true)]⟩
theorem ok059_0014 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0014 = true := by decide +kernel

def job059_0015 : Job table059 :=
  ⟨Adaptive.basis0012, some columns059_003, values059% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice059_000_0, true)]⟩
theorem ok059_0015 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0015 = true := by decide +kernel

def job059_0016 : Job table059 :=
  ⟨Adaptive.basis0496, some columns059_003, values059% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice059_000_0, true)]⟩
theorem ok059_0016 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0016 = true := by decide +kernel

def job059_0017 : Job table059 :=
  ⟨Adaptive.basis0227, some columns059_004, values059% Adaptive.basis0227, 0, (0,0,1), 4634940272748555079170721146, 1895, [(slice059_000_0, false)]⟩
theorem ok059_0017 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0017 = true := by decide +kernel


end Stage7C.Sign
