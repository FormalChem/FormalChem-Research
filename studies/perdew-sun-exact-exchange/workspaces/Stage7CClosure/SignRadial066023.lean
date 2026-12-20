import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns066007
import Stage7CClosure.SignColumns066008
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0138 : Job table066 :=
  ⟨Adaptive.basis0609, some columns066_031, values066% Adaptive.basis0609, 0, (0,0,1), 76321277952469202660597764, 1985, [(slice066_001_0, false)]⟩
theorem ok066_0138 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0138 = true := by decide +kernel

def job066_0139 : Job table066 :=
  ⟨Adaptive.basis0610, some columns066_031, values066% Adaptive.basis0610, 0, (0,0,1), 79328735767482249644851669, 1985, [(slice066_001_0, false)]⟩
theorem ok066_0139 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0139 = true := by decide +kernel

def job066_0140 : Job table066 :=
  ⟨Adaptive.basis0611, some columns066_032, values066% Adaptive.basis0611, 0, (0,0,1), 71718375157372462106187794, 1986, [(slice066_001_0, false)]⟩
theorem ok066_0140 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0140 = true := by decide +kernel

def job066_0141 : Job table066 :=
  ⟨Adaptive.basis0612, some columns066_032, values066% Adaptive.basis0612, 0, (0,0,1), 63067995360468290343363836, 1987, [(slice066_001_0, false)]⟩
theorem ok066_0141 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0141 = true := by decide +kernel

def job066_0142 : Job table066 :=
  ⟨Adaptive.basis0613, some columns066_033, values066% Adaptive.basis0613, 0, (0,0,1), 80958402937942386558452026, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0142 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0142 = true := by decide +kernel

def job066_0143 : Job table066 :=
  ⟨radial0093, some columns066_033, values066% radial0093, 0, (0,0,1), 84287916873858418401040408, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0143 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0143 = true := by decide +kernel


end Stage7C.Sign
