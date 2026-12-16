import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.AdaptiveBasis046
import Stage7CClosure.SignColumns066006
import Stage7CClosure.SignColumns066007
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0108 : Job table066 :=
  ⟨Adaptive.basis0170, some columns066_027, values066% Adaptive.basis0170, 0, (0,0,1), 49946812644981884203846376, 1966, [(slice066_001_0, false)]⟩
theorem ok066_0108 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0108 = true := by decide +kernel

def job066_0109 : Job table066 :=
  ⟨Adaptive.basis0171, some columns066_027, values066% Adaptive.basis0171, 0, (0,0,1), 44961438046411260528121508, 1966, [(slice066_001_0, false)]⟩
theorem ok066_0109 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0109 = true := by decide +kernel

def job066_0110 : Job table066 :=
  ⟨Adaptive.basis0172, some columns066_027, values066% Adaptive.basis0172, 0, (0,0,1), 51285014479226620321453227, 1967, [(slice066_001_0, false)]⟩
theorem ok066_0110 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0110 = true := by decide +kernel

def job066_0111 : Job table066 :=
  ⟨Adaptive.basis0276, some columns066_027, values066% Adaptive.basis0276, 0, (0,0,1), 56832317296765366832976922, 1967, [(slice066_001_0, false)]⟩
theorem ok066_0111 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0111 = true := by decide +kernel

def job066_0112 : Job table066 :=
  ⟨Adaptive.basis0277, some columns066_027, values066% Adaptive.basis0277, 0, (0,0,1), 61199000664636539508313201, 1968, [(slice066_001_0, false)]⟩
theorem ok066_0112 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0112 = true := by decide +kernel

def job066_0113 : Job table066 :=
  ⟨Adaptive.basis0069, some columns066_028, values066% Adaptive.basis0069, 0, (0,0,1), 85621970952045276849370221, 1969, [(slice066_001_0, false)]⟩
theorem ok066_0113 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0113 = true := by decide +kernel


end Stage7C.Sign
