import Stage7CClosure.AdaptiveBasis061
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns066002
import Stage7CClosure.SignWindows066000
import Stage7CClosure.SignWindows066001
import Stage7CClosure.SignWindows066002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0054 : Job table066 :=
  ⟨Adaptive.basis0507, some columns066_011, values066% Adaptive.basis0507, 0, (0,0,1), 79676412910076827461003673, 1928, [(slice066_001_0, false)]⟩
theorem ok066_0054 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0054 = true := by decide +kernel

def job066_0055 : Job table066 :=
  ⟨Adaptive.basis0508, some columns066_011, values066% Adaptive.basis0508, 0, (0,0,1), 80308266174651873269723399, 1929, [(slice066_001_0, false)]⟩
theorem ok066_0055 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0055 = true := by decide +kernel

def job066_0056 : Job table066 :=
  ⟨Adaptive.basis0369, some columns066_011, values066% Adaptive.basis0369, 0, (0,0,1), 80323083651769153715553147, 1929, [(slice066_001_0, false)]⟩
theorem ok066_0056 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0056 = true := by decide +kernel

def job066_0057 : Job table066 :=
  ⟨Adaptive.basis0370, some columns066_011, values066% Adaptive.basis0370, 0, (0,0,1), 80060728895978815901479866, 1929, [(slice066_001_0, false)]⟩
theorem ok066_0057 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0057 = true := by decide +kernel

def job066_0058 : Job table066 :=
  ⟨radial0086, some columns066_011, values066% radial0086, 0, (0,0,1), 2322319160771857650091227, 1930, [(slice066_000_0, false), (slice066_002_0, false)]⟩
theorem ok066_0058 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0058 = true := by decide +kernel

def job066_0059 : Job table066 :=
  ⟨radial0087, some columns066_011, values066% radial0087, 0, (0,0,1), 17526228392019203127990373, 1931, [(slice066_001_0, false)]⟩
theorem ok066_0059 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0059 = true := by decide +kernel


end Stage7C.Sign
