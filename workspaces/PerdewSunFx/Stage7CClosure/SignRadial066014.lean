import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.SignColumns066004
import Stage7CClosure.SignColumns066005
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0084 : Job table066 :=
  ⟨Adaptive.basis0266, some columns066_019, values066% Adaptive.basis0266, 0, (0,0,1), 79427232651305086266267961, 1951, [(slice066_001_0, false)]⟩
theorem ok066_0084 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0084 = true := by decide +kernel

def job066_0085 : Job table066 :=
  ⟨Adaptive.basis0267, some columns066_020, values066% Adaptive.basis0267, 0, (0,0,1), 82785834236450068884220275, 1951, [(slice066_001_0, false)]⟩
theorem ok066_0085 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0085 = true := by decide +kernel

def job066_0086 : Job table066 :=
  ⟨Adaptive.basis0268, some columns066_020, values066% Adaptive.basis0268, 0, (0,0,1), 95443093615165148950603495, 1952, [(slice066_001_0, false)]⟩
theorem ok066_0086 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0086 = true := by decide +kernel

def job066_0087 : Job table066 :=
  ⟨Adaptive.basis0403, some columns066_020, values066% Adaptive.basis0403, 0, (0,0,1), 93980564274136769929793646, 1953, [(slice066_001_0, false)]⟩
theorem ok066_0087 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0087 = true := by decide +kernel

def job066_0088 : Job table066 :=
  ⟨Adaptive.basis0404, some columns066_020, values066% Adaptive.basis0404, 0, (0,0,1), 89642753135663514968604132, 1953, [(slice066_001_0, false)]⟩
theorem ok066_0088 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0088 = true := by decide +kernel

def job066_0089 : Job table066 :=
  ⟨Adaptive.basis0270, some columns066_021, values066% Adaptive.basis0270, 0, (0,0,1), 83473462476345983136989723, 1954, [(slice066_001_0, false)]⟩
theorem ok066_0089 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0089 = true := by decide +kernel


end Stage7C.Sign
