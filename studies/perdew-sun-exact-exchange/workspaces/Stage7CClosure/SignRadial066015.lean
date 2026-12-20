import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.SignColumns066005
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0090 : Job table066 :=
  ⟨Adaptive.basis0271, some columns066_021, values066% Adaptive.basis0271, 0, (0,0,1), 80749794072634991046177195, 1955, [(slice066_001_0, false)]⟩
theorem ok066_0090 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0090 = true := by decide +kernel

def job066_0091 : Job table066 :=
  ⟨Adaptive.basis0272, some columns066_021, values066% Adaptive.basis0272, 0, (0,0,1), 77891862377397360546713482, 1955, [(slice066_001_0, false)]⟩
theorem ok066_0091 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0091 = true := by decide +kernel

def job066_0092 : Job table066 :=
  ⟨Adaptive.basis0273, some columns066_022, values066% Adaptive.basis0273, 0, (0,0,1), 73252779607373676157172257, 1956, [(slice066_001_0, false)]⟩
theorem ok066_0092 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0092 = true := by decide +kernel

def job066_0093 : Job table066 :=
  ⟨Adaptive.basis0155, some columns066_022, values066% Adaptive.basis0155, 0, (0,0,1), 71691927841042763444710393, 1957, [(slice066_001_0, false)]⟩
theorem ok066_0093 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0093 = true := by decide +kernel

def job066_0094 : Job table066 :=
  ⟨Adaptive.basis0156, some columns066_023, values066% Adaptive.basis0156, 0, (0,0,1), 36459835852679420190108420, 1957, [(slice066_001_0, false)]⟩
theorem ok066_0094 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0094 = true := by decide +kernel

def job066_0095 : Job table066 :=
  ⟨Adaptive.basis0157, some columns066_023, values066% Adaptive.basis0157, 0, (0,0,1), 42329454407274024326586443, 1958, [(slice066_001_0, false)]⟩
theorem ok066_0095 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0095 = true := by decide +kernel


end Stage7C.Sign
