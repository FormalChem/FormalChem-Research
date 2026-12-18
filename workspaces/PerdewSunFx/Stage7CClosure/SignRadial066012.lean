import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.SignColumns066003
import Stage7CClosure.SignColumns066004
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0072 : Job table066 :=
  ⟨Adaptive.basis0254, some columns066_015, values066% Adaptive.basis0254, 0, (0,0,1), 58361975470451466726135904, 1942, [(slice066_001_0, false)]⟩
theorem ok066_0072 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0072 = true := by decide +kernel

def job066_0073 : Job table066 :=
  ⟨Adaptive.basis0255, some columns066_015, values066% Adaptive.basis0255, 0, (0,0,1), 78341174751544339944869854, 1942, [(slice066_001_0, false)]⟩
theorem ok066_0073 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0073 = true := by decide +kernel

def job066_0074 : Job table066 :=
  ⟨Adaptive.basis0256, some columns066_016, values066% Adaptive.basis0256, 0, (0,0,1), 81909107198682594542930405, 1943, [(slice066_001_0, false)]⟩
theorem ok066_0074 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0074 = true := by decide +kernel

def job066_0075 : Job table066 :=
  ⟨Adaptive.basis0257, some columns066_016, values066% Adaptive.basis0257, 0, (0,0,1), 56121180678063715002269710, 1944, [(slice066_001_0, false)]⟩
theorem ok066_0075 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0075 = true := by decide +kernel

def job066_0076 : Job table066 :=
  ⟨Adaptive.basis0258, some columns066_016, values066% Adaptive.basis0258, 0, (0,0,1), 56751348010453766757936337, 1945, [(slice066_001_0, false)]⟩
theorem ok066_0076 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0076 = true := by decide +kernel

def job066_0077 : Job table066 :=
  ⟨Adaptive.basis0259, some columns066_016, values066% Adaptive.basis0259, 0, (0,0,1), 57124789072038359157785282, 1946, [(slice066_001_0, false)]⟩
theorem ok066_0077 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0077 = true := by decide +kernel


end Stage7C.Sign
