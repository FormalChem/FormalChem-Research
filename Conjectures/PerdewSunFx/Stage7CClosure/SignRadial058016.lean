import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.SignColumns058000
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0096 : Job table058 :=
  ⟨Adaptive.basis0139, some columns058_000, values058% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice058_000_0, false)]⟩
theorem ok058_0096 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0096 = true := by decide +kernel

def job058_0097 : Job table058 :=
  ⟨Adaptive.basis0026, some columns058_000, values058% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice058_000_0, false)]⟩
theorem ok058_0097 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0097 = true := by decide +kernel

def part058_0098 : Part table058 := (139810112, 0, (0,0,1), .inr [(slice058_000_0, false)])
theorem ok058_0098 : check table058 33008353979342865385572654764785664 39498725052511399921235775176310784 134217728 0 part058_0098 = true := by decide +kernel

def part058_0099 : Part table058 := (181753152, 0, (0,0,1), .inr [(slice058_000_0, false)])
theorem ok058_0099 : check table058 33008353979342865385572654764785664 39498725052511399921235775176310784 139810112 0 part058_0099 = true := by decide +kernel

def part058_0100 : Part table058 := (223696192, 0, (0,0,1), .inr [(slice058_000_0, false)])
theorem ok058_0100 : check table058 33008353979342865385572654764785664 39498725052511399921235775176310784 181753152 0 part058_0100 = true := by decide +kernel

def part058_0101 : Part table058 := (265639232, 0, (0,0,1), .inr [(slice058_000_0, false)])
theorem ok058_0101 : check table058 33008353979342865385572654764785664 39498725052511399921235775176310784 223696192 0 part058_0101 = true := by decide +kernel


end Stage7C.Sign
