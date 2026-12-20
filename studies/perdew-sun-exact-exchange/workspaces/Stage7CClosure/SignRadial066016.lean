import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.AdaptiveBasis027
import Stage7CClosure.SignColumns066006
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0096 : Job table066 :=
  ⟨Adaptive.basis0158, some columns066_024, values066% Adaptive.basis0158, 0, (0,0,1), 47162821363609537184627253, 1959, [(slice066_001_0, false)]⟩
theorem ok066_0096 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0096 = true := by decide +kernel

def job066_0097 : Job table066 :=
  ⟨Adaptive.basis0159, some columns066_024, values066% Adaptive.basis0159, 0, (0,0,1), 52648672773361884008231130, 1959, [(slice066_001_0, false)]⟩
theorem ok066_0097 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0097 = true := by decide +kernel

def job066_0098 : Job table066 :=
  ⟨Adaptive.basis0160, some columns066_024, values066% Adaptive.basis0160, 0, (0,0,1), 57497158118577871046488014, 1960, [(slice066_001_0, false)]⟩
theorem ok066_0098 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0098 = true := by decide +kernel

def job066_0099 : Job table066 :=
  ⟨Adaptive.basis0161, some columns066_025, values066% Adaptive.basis0161, 0, (0,0,1), 61451568886135429628774508, 1960, [(slice066_001_0, false)]⟩
theorem ok066_0099 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0099 = true := by decide +kernel

def job066_0100 : Job table066 :=
  ⟨Adaptive.basis0162, some columns066_025, values066% Adaptive.basis0162, 0, (0,0,1), 64688229111067701221876174, 1961, [(slice066_001_0, false)]⟩
theorem ok066_0100 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0100 = true := by decide +kernel

def job066_0101 : Job table066 :=
  ⟨Adaptive.basis0163, some columns066_025, values066% Adaptive.basis0163, 0, (0,0,1), 64422371698724768057250475, 1962, [(slice066_001_0, false)]⟩
theorem ok066_0101 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0101 = true := by decide +kernel


end Stage7C.Sign
