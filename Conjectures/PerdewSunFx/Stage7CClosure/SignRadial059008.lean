import Stage7CClosure.AdaptiveBasis053
import Stage7CClosure.AdaptiveBasis054
import Stage7CClosure.SignBasis002
import Stage7CClosure.SignColumns059006
import Stage7CClosure.SignColumns059007
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0048 : Job table059 :=
  ⟨radial0014, some columns059_026, values059% radial0014, 0, (0,0,1), 94987261569835168273179595, 1980, [(slice059_000_0, false)]⟩
theorem ok059_0048 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0048 = true := by decide +kernel

def job059_0049 : Job table059 :=
  ⟨radial0015, some columns059_027, values059% radial0015, 0, (0,0,1), 91413913436231731182178727, 1982, [(slice059_000_0, false)]⟩
theorem ok059_0049 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0049 = true := by decide +kernel

def job059_0050 : Job table059 :=
  ⟨Adaptive.basis0323, some columns059_027, values059% Adaptive.basis0323, 0, (0,0,1), 19103742726755908224878316, 1984, [(slice059_000_0, false)]⟩
theorem ok059_0050 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0050 = true := by decide +kernel

def job059_0051 : Job table059 :=
  ⟨Adaptive.basis0324, some columns059_028, values059% Adaptive.basis0324, 0, (0,0,1), 63614529782137134132131370, 1987, [(slice059_000_0, false)]⟩
theorem ok059_0051 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0051 = true := by decide +kernel

def job059_0052 : Job table059 :=
  ⟨Adaptive.basis0325, some columns059_029, values059% Adaptive.basis0325, 0, (0,0,1), 94156459663938258620555171, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0052 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0052 = true := by decide +kernel

def job059_0053 : Job table059 :=
  ⟨Adaptive.basis0326, some columns059_030, values059% Adaptive.basis0326, 0, (0,0,1), 96521605594444534484346023, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0053 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0053 = true := by decide +kernel


end Stage7C.Sign
