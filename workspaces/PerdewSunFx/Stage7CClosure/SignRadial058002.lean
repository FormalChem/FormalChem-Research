import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns058000
import Stage7CClosure.SignColumns058001
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0012 : Job table058 :=
  ⟨radial0000, some columns058_001, values058% radial0000, 0, (0,0,1), 201753342391223032926820070532, 1435, [(slice058_000_0, false)]⟩
theorem ok058_0012 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0012 = true := by decide +kernel

def job058_0013 : Job table058 :=
  ⟨Adaptive.basis0010, some columns058_001, values058% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice058_000_0, false)]⟩
theorem ok058_0013 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0013 = true := by decide +kernel

def job058_0014 : Job table058 :=
  ⟨Adaptive.basis0011, some columns058_002, values058% Adaptive.basis0011, 0, (0,0,1), 547672155450647936192717759728, 1761, [(slice058_000_0, false)]⟩
theorem ok058_0014 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0014 = true := by decide +kernel

def job058_0015 : Job table058 :=
  ⟨Adaptive.basis0012, some columns058_003, values058% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice058_000_0, true)]⟩
theorem ok058_0015 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0015 = true := by decide +kernel

def job058_0016 : Job table058 :=
  ⟨Adaptive.basis0496, some columns058_003, values058% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice058_000_0, true)]⟩
theorem ok058_0016 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0016 = true := by decide +kernel

def job058_0017 : Job table058 :=
  ⟨Adaptive.basis0227, some columns058_004, values058% Adaptive.basis0227, 0, (0,0,1), 4634940272748555079170721146, 1895, [(slice058_000_0, false)]⟩
theorem ok058_0017 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0017 = true := by decide +kernel


end Stage7C.Sign
