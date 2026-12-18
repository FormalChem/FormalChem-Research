import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns066008
import Stage7CClosure.SignColumns066009
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0144 : Job table066 :=
  ⟨radial0094, some columns066_033, values066% radial0094, 0, (0,0,1), 86894144403944730859170533, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0144 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0144 = true := by decide +kernel

def job066_0145 : Job table066 :=
  ⟨Adaptive.basis0549, some columns066_034, values066% Adaptive.basis0549, 0, (0,0,1), 17385202424222997991407887, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0145 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0145 = true := by decide +kernel

def job066_0146 : Job table066 :=
  ⟨Adaptive.basis0550, some columns066_034, values066% Adaptive.basis0550, 0, (0,0,1), 41678807554838033253583406, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0146 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0146 = true := by decide +kernel

def job066_0147 : Job table066 :=
  ⟨Adaptive.basis0455, some columns066_035, values066% Adaptive.basis0455, 0, (0,0,1), 46739188434609071778525681, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0147 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0147 = true := by decide +kernel

def job066_0148 : Job table066 :=
  ⟨Adaptive.basis0456, some columns066_035, values066% Adaptive.basis0456, 0, (0,0,1), 61240057964878512133628034, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0148 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0148 = true := by decide +kernel

def job066_0149 : Job table066 :=
  ⟨radial0071, some columns066_036, values066% radial0071, 0, (0,0,1), 53197010648418728857203357, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0149 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0149 = true := by decide +kernel


end Stage7C.Sign
