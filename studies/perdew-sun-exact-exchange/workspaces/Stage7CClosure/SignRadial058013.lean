import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns058000
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0078 : Job table058 :=
  ⟨Adaptive.basis0220, some columns058_000, values058% Adaptive.basis0220, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice058_000_0, false)]⟩
theorem ok058_0078 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0078 = true := by decide +kernel

def job058_0079 : Job table058 :=
  ⟨Adaptive.basis0128, some columns058_000, values058% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice058_000_0, false)]⟩
theorem ok058_0079 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0079 = true := by decide +kernel

def job058_0080 : Job table058 :=
  ⟨Adaptive.basis0129, some columns058_000, values058% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice058_000_0, false)]⟩
theorem ok058_0080 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0080 = true := by decide +kernel

def job058_0081 : Job table058 :=
  ⟨Adaptive.basis0344, some columns058_000, values058% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice058_000_0, false)]⟩
theorem ok058_0081 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0081 = true := by decide +kernel

def job058_0082 : Job table058 :=
  ⟨Adaptive.basis0221, some columns058_000, values058% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice058_000_0, false)]⟩
theorem ok058_0082 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0082 = true := by decide +kernel

def job058_0083 : Job table058 :=
  ⟨Adaptive.basis0345, some columns058_000, values058% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice058_000_0, false)]⟩
theorem ok058_0083 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0083 = true := by decide +kernel


end Stage7C.Sign
