import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis031
import Stage7CClosure.AdaptiveBasis032
import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.SignColumns059007
import Stage7CClosure.SignColumns059008
import Stage7CClosure.SignColumns059009
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0054 : Job table059 :=
  ⟨Adaptive.basis0190, some columns059_031, values059% Adaptive.basis0190, 0, (0,0,1), 37572820610821095857379460, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0054 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0054 = true := by decide +kernel

def job059_0055 : Job table059 :=
  ⟨Adaptive.basis0191, some columns059_032, values059% Adaptive.basis0191, 0, (0,0,1), 30688349395509160865763813, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0055 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0055 = true := by decide +kernel

def job059_0056 : Job table059 :=
  ⟨Adaptive.basis0551, some columns059_033, values059% Adaptive.basis0551, 0, (0,0,1), 50645563943429944867044714, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0056 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0056 = true := by decide +kernel

def job059_0057 : Job table059 :=
  ⟨Adaptive.basis0552, some columns059_034, values059% Adaptive.basis0552, 0, (0,0,1), 43436954559902104643069542, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0057 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0057 = true := by decide +kernel

def job059_0058 : Job table059 :=
  ⟨Adaptive.basis0193, some columns059_035, values059% Adaptive.basis0193, 0, (0,0,1), 6797447141380046143368489, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0058 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0058 = true := by decide +kernel

def job059_0059 : Job table059 :=
  ⟨Adaptive.basis0017, some columns059_036, values059% Adaptive.basis0017, 0, (0,0,1), 1899314124485884696225382, 1988, [(slice059_000_0, false)]⟩
theorem ok059_0059 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0059 = true := by decide +kernel


end Stage7C.Sign
