import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns059000
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0090 : Job table059 :=
  ⟨Adaptive.basis0135, some columns059_000, values059% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice059_000_0, false)]⟩
theorem ok059_0090 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0090 = true := by decide +kernel

def job059_0091 : Job table059 :=
  ⟨Adaptive.basis0492, some columns059_000, values059% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice059_000_0, false)]⟩
theorem ok059_0091 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0091 = true := by decide +kernel

def job059_0092 : Job table059 :=
  ⟨Adaptive.basis0136, some columns059_000, values059% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice059_000_0, false)]⟩
theorem ok059_0092 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0092 = true := by decide +kernel

def job059_0093 : Job table059 :=
  ⟨Adaptive.basis0137, some columns059_000, values059% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice059_000_0, false)]⟩
theorem ok059_0093 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0093 = true := by decide +kernel

def job059_0094 : Job table059 :=
  ⟨Adaptive.basis0138, some columns059_000, values059% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice059_000_0, false)]⟩
theorem ok059_0094 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0094 = true := by decide +kernel

def job059_0095 : Job table059 :=
  ⟨Adaptive.basis0347, some columns059_000, values059% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice059_000_0, false)]⟩
theorem ok059_0095 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0095 = true := by decide +kernel


end Stage7C.Sign
