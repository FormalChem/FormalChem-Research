import Stage7CClosure.AdaptiveBasis009
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignBasis001
import Stage7CClosure.SignColumns058004
import Stage7CClosure.SignColumns058005
import Stage7CClosure.SignColumns058006
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0036 : Job table058 :=
  ⟨Adaptive.basis0057, some columns058_019, values058% Adaptive.basis0057, 0, (0,0,1), 52443076047403905508795118, 1955, [(slice058_000_0, false)]⟩
theorem ok058_0036 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0036 = true := by decide +kernel

def job058_0037 : Job table058 :=
  ⟨radial0004, some columns058_020, values058% radial0004, 0, (0,0,1), 24369478772465877433737029, 1958, [(slice058_000_0, false)]⟩
theorem ok058_0037 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0037 = true := by decide +kernel

def job058_0038 : Job table058 :=
  ⟨radial0005, some columns058_021, values058% radial0005, 0, (0,0,1), 40547462808814340730099715, 1960, [(slice058_000_0, false)]⟩
theorem ok058_0038 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0038 = true := by decide +kernel

def job058_0039 : Job table058 :=
  ⟨radial0006, some columns058_022, values058% radial0006, 0, (0,0,1), 27894081500042347602945226, 1963, [(slice058_000_0, false)]⟩
theorem ok058_0039 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0039 = true := by decide +kernel

def job058_0040 : Job table058 :=
  ⟨radial0007, some columns058_023, values058% radial0007, 0, (0,0,1), 1710804241875033226478442, 1965, [(slice058_000_0, false)]⟩
theorem ok058_0040 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0040 = true := by decide +kernel

def job058_0041 : Job table058 :=
  ⟨radial0008, some columns058_024, values058% radial0008, 0, (0,0,1), 58168126038553000826669233, 1967, [(slice058_000_0, false)]⟩
theorem ok058_0041 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0041 = true := by decide +kernel


end Stage7C.Sign
