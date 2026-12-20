import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns059000
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0084 : Job table059 :=
  ⟨Adaptive.basis0491, some columns059_000, values059% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice059_000_0, false)]⟩
theorem ok059_0084 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0084 = true := by decide +kernel

def job059_0085 : Job table059 :=
  ⟨Adaptive.basis0222, some columns059_000, values059% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice059_000_0, false)]⟩
theorem ok059_0085 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0085 = true := by decide +kernel

def job059_0086 : Job table059 :=
  ⟨Adaptive.basis0132, some columns059_000, values059% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice059_000_0, false)]⟩
theorem ok059_0086 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0086 = true := by decide +kernel

def job059_0087 : Job table059 :=
  ⟨Adaptive.basis0133, some columns059_000, values059% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice059_000_0, false)]⟩
theorem ok059_0087 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0087 = true := by decide +kernel

def job059_0088 : Job table059 :=
  ⟨Adaptive.basis0346, some columns059_000, values059% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice059_000_0, false)]⟩
theorem ok059_0088 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0088 = true := by decide +kernel

def job059_0089 : Job table059 :=
  ⟨Adaptive.basis0134, some columns059_000, values059% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice059_000_0, false)]⟩
theorem ok059_0089 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0089 = true := by decide +kernel


end Stage7C.Sign
