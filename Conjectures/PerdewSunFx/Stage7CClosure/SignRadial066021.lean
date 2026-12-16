import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns066007
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0126 : Job table066 :=
  ⟨Adaptive.basis0082, some columns066_029, values066% Adaptive.basis0082, 0, (0,0,1), 96045612889923217479594094, 1975, [(slice066_001_0, false)]⟩
theorem ok066_0126 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0126 = true := by decide +kernel

def job066_0127 : Job table066 :=
  ⟨radial0041, some columns066_029, values066% radial0041, 0, (0,0,1), 5951632096644231219964218, 1976, [(slice066_001_0, false)]⟩
theorem ok066_0127 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0127 = true := by decide +kernel

def job066_0128 : Job table066 :=
  ⟨Adaptive.basis0085, some columns066_030, values066% Adaptive.basis0085, 0, (0,0,1), 90495465370475741208654199, 1977, [(slice066_001_0, false)]⟩
theorem ok066_0128 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0128 = true := by decide +kernel

def job066_0129 : Job table066 :=
  ⟨Adaptive.basis0086, some columns066_030, values066% Adaptive.basis0086, 0, (0,0,1), 95601401989654893661070226, 1977, [(slice066_001_0, false)]⟩
theorem ok066_0129 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0129 = true := by decide +kernel

def job066_0130 : Job table066 :=
  ⟨Adaptive.basis0087, some columns066_030, values066% Adaptive.basis0087, 0, (0,0,1), 100235111036076520322824835, 1978, [(slice066_001_0, false)]⟩
theorem ok066_0130 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0130 = true := by decide +kernel

def job066_0131 : Job table066 :=
  ⟨Adaptive.basis0088, some columns066_030, values066% Adaptive.basis0088, 0, (0,0,1), 104438189932870289395936831, 1978, [(slice066_001_0, false)]⟩
theorem ok066_0131 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0131 = true := by decide +kernel


end Stage7C.Sign
