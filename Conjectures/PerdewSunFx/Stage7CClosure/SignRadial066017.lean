import Stage7CClosure.AdaptiveBasis027
import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.SignColumns066006
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0102 : Job table066 :=
  ⟨Adaptive.basis0164, some columns066_026, values066% Adaptive.basis0164, 0, (0,0,1), 51814575042759554834379567, 1962, [(slice066_001_0, false)]⟩
theorem ok066_0102 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0102 = true := by decide +kernel

def job066_0103 : Job table066 :=
  ⟨Adaptive.basis0165, some columns066_026, values066% Adaptive.basis0165, 0, (0,0,1), 53942002774365201956541317, 1963, [(slice066_001_0, false)]⟩
theorem ok066_0103 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0103 = true := by decide +kernel

def job066_0104 : Job table066 :=
  ⟨Adaptive.basis0166, some columns066_026, values066% Adaptive.basis0166, 0, (0,0,1), 55702448443172389186827253, 1963, [(slice066_001_0, false)]⟩
theorem ok066_0104 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0104 = true := by decide +kernel

def job066_0105 : Job table066 :=
  ⟨Adaptive.basis0167, some columns066_026, values066% Adaptive.basis0167, 0, (0,0,1), 57149296829195542014018247, 1964, [(slice066_001_0, false)]⟩
theorem ok066_0105 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0105 = true := by decide +kernel

def job066_0106 : Job table066 :=
  ⟨Adaptive.basis0168, some columns066_026, values066% Adaptive.basis0168, 0, (0,0,1), 58321916198652168863782520, 1965, [(slice066_001_0, false)]⟩
theorem ok066_0106 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0106 = true := by decide +kernel

def job066_0107 : Job table066 :=
  ⟨Adaptive.basis0169, some columns066_027, values066% Adaptive.basis0169, 0, (0,0,1), 29732987737872936843036707, 1965, [(slice066_001_0, false)]⟩
theorem ok066_0107 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0107 = true := by decide +kernel


end Stage7C.Sign
