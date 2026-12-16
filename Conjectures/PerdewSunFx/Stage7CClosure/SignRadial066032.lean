import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.SignColumns066000
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0192 : Job table066 :=
  ⟨Adaptive.basis0139, some columns066_000, values066% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice066_001_0, false)]⟩
theorem ok066_0192 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0192 = true := by decide +kernel

def job066_0193 : Job table066 :=
  ⟨Adaptive.basis0026, some columns066_000, values066% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice066_001_0, false)]⟩
theorem ok066_0193 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0193 = true := by decide +kernel

def part066_0194 : Part table066 := (139810112, 0, (0,0,1), .inr [(slice066_001_0, false)])
theorem ok066_0194 : check table066 144642736437841659398978325843017728 170604220730515797541630807489118208 134217728 0 part066_0194 = true := by decide +kernel

def part066_0195 : Part table066 := (181753152, 0, (0,0,1), .inr [(slice066_001_0, false)])
theorem ok066_0195 : check table066 144642736437841659398978325843017728 170604220730515797541630807489118208 139810112 0 part066_0195 = true := by decide +kernel

def part066_0196 : Part table066 := (223696192, 0, (0,0,1), .inr [(slice066_001_0, false)])
theorem ok066_0196 : check table066 144642736437841659398978325843017728 170604220730515797541630807489118208 181753152 0 part066_0196 = true := by decide +kernel

def part066_0197 : Part table066 := (265639232, 0, (0,0,1), .inr [(slice066_001_0, false)])
theorem ok066_0197 : check table066 144642736437841659398978325843017728 170604220730515797541630807489118208 223696192 0 part066_0197 = true := by decide +kernel


end Stage7C.Sign
