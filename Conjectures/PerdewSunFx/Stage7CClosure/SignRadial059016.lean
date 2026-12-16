import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.SignColumns059000
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0096 : Job table059 :=
  ⟨Adaptive.basis0139, some columns059_000, values059% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice059_000_0, false)]⟩
theorem ok059_0096 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0096 = true := by decide +kernel

def job059_0097 : Job table059 :=
  ⟨Adaptive.basis0026, some columns059_000, values059% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice059_000_0, false)]⟩
theorem ok059_0097 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0097 = true := by decide +kernel

def part059_0098 : Part table059 := (139810112, 0, (0,0,1), .inr [(slice059_000_0, false)])
theorem ok059_0098 : check table059 39498725052511399921235775176310784 45989096125679934456898895587835904 134217728 0 part059_0098 = true := by decide +kernel

def part059_0099 : Part table059 := (181753152, 0, (0,0,1), .inr [(slice059_000_0, false)])
theorem ok059_0099 : check table059 39498725052511399921235775176310784 45989096125679934456898895587835904 139810112 0 part059_0099 = true := by decide +kernel

def part059_0100 : Part table059 := (223696192, 0, (0,0,1), .inr [(slice059_000_0, false)])
theorem ok059_0100 : check table059 39498725052511399921235775176310784 45989096125679934456898895587835904 181753152 0 part059_0100 = true := by decide +kernel

def part059_0101 : Part table059 := (265639232, 0, (0,0,1), .inr [(slice059_000_0, false)])
theorem ok059_0101 : check table059 39498725052511399921235775176310784 45989096125679934456898895587835904 223696192 0 part059_0101 = true := by decide +kernel


end Stage7C.Sign
