import Stage7CClosure.AdaptiveBasis007
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.AdaptiveBasis083
import Stage7CClosure.SignColumns059001
import Stage7CClosure.SignColumns059002
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0018 : Job table059 :=
  ⟨Adaptive.basis0497, some columns059_005, values059% Adaptive.basis0497, 0, (0,0,1), 1958475413250550687093467168, 1900, [(slice059_000_0, false)]⟩
theorem ok059_0018 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0018 = true := by decide +kernel

def job059_0019 : Job table059 :=
  ⟨Adaptive.basis0498, some columns059_006, values059% Adaptive.basis0498, 0, (0,0,1), 553581961778312799289795903, 1910, [(slice059_000_0, true)]⟩
theorem ok059_0019 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0019 = true := by decide +kernel

def job059_0020 : Job table059 :=
  ⟨Adaptive.basis0042, some columns059_007, values059% Adaptive.basis0042, 0, (0,0,1), 183632894357077064130832581, 1919, [(slice059_000_0, true)]⟩
theorem ok059_0020 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0020 = true := by decide +kernel

def job059_0021 : Job table059 :=
  ⟨Adaptive.basis0140, some columns059_007, values059% Adaptive.basis0140, 0, (0,0,1), 55054828565581999363422631, 1921, [(slice059_000_0, true)]⟩
theorem ok059_0021 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0021 = true := by decide +kernel

def job059_0022 : Job table059 :=
  ⟨Adaptive.basis0043, some columns059_008, values059% Adaptive.basis0043, 0, (0,0,1), 28227163698995136446724021, 1923, [(slice059_000_0, true)]⟩
theorem ok059_0022 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0022 = true := by decide +kernel

def job059_0023 : Job table059 :=
  ⟨Adaptive.basis0044, some columns059_009, values059% Adaptive.basis0044, 0, (0,0,1), 80353772595521650713553813, 1925, [(slice059_000_0, true)]⟩
theorem ok059_0023 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0023 = true := by decide +kernel


end Stage7C.Sign
