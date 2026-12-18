import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0198 : Job table067 :=
  ⟨Adaptive.basis0026, some columns067_000, values067% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice067_001_0, false)]⟩
theorem ok067_0198 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0198 = true := by decide +kernel

def part067_0199 : Part table067 := (139810112, 0, (0,0,1), .inr [(slice067_001_0, false)])
theorem ok067_0199 : check table067 170604220730515797541630807489118208 212142595598794418569874778122878976 134217728 0 part067_0199 = true := by decide +kernel

def part067_0200 : Part table067 := (181753152, 0, (0,0,1), .inr [(slice067_001_0, false)])
theorem ok067_0200 : check table067 170604220730515797541630807489118208 212142595598794418569874778122878976 139810112 0 part067_0200 = true := by decide +kernel

def part067_0201 : Part table067 := (223696192, 0, (0,0,1), .inr [(slice067_001_0, false)])
theorem ok067_0201 : check table067 170604220730515797541630807489118208 212142595598794418569874778122878976 181753152 0 part067_0201 = true := by decide +kernel

def part067_0202 : Part table067 := (265639232, 0, (0,0,1), .inr [(slice067_001_0, false)])
theorem ok067_0202 : check table067 170604220730515797541630807489118208 212142595598794418569874778122878976 223696192 0 part067_0202 = true := by decide +kernel

def part067_0203 : Part table067 := (307582272, 0, (0,0,1), .inr [(slice067_001_0, false)])
theorem ok067_0203 : check table067 170604220730515797541630807489118208 212142595598794418569874778122878976 265639232 0 part067_0203 = true := by decide +kernel


end Stage7C.Sign
