import Stage7CClosure.AdaptiveBasis034
import Stage7CClosure.AdaptiveBasis056
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis103
import Stage7CClosure.SignColumns059009
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0060 : Job table059 :=
  ⟨Adaptive.basis0461, some columns059_036, values059% Adaptive.basis0461, 0, (0,0,1), 1364266976692263701239978, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0060 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0060 = true := by decide +kernel

def job059_0061 : Job table059 :=
  ⟨Adaptive.basis0553, some columns059_037, values059% Adaptive.basis0553, 0, (0,0,1), 839766682148996009452120, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0061 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0061 = true := by decide +kernel

def job059_0062 : Job table059 :=
  ⟨Adaptive.basis0622, some columns059_038, values059% Adaptive.basis0622, 0, (0,0,1), 1340430736580263556765013, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0062 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0062 = true := by decide +kernel

def job059_0063 : Job table059 :=
  ⟨Adaptive.basis0338, some columns059_038, values059% Adaptive.basis0338, 0, (0,0,1), 1340184779992614096076799, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0063 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0063 = true := by decide +kernel

def job059_0064 : Job table059 :=
  ⟨Adaptive.basis0623, some columns059_038, values059% Adaptive.basis0623, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0064 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0064 = true := by decide +kernel

def job059_0065 : Job table059 :=
  ⟨Adaptive.basis0207, some columns059_039, values059% Adaptive.basis0207, 0, (0,0,1), 1339692866817315174700373, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0065 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0065 = true := by decide +kernel


end Stage7C.Sign
