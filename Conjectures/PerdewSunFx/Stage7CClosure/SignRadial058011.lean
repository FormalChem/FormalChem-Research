import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis035
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.SignBasis002
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns058010
import Stage7CClosure.SignColumns058011
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0066 : Job table058 :=
  ⟨radial0017, some columns058_040, values058% radial0017, 0, (0,0,1), 716612112028519489106949, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0066 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0066 = true := by decide +kernel

def job058_0067 : Job table058 :=
  ⟨radial0018, some columns058_040, values058% radial0018, 0, (0,0,1), 260531463052182698956368, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0067 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0067 = true := by decide +kernel

def job058_0068 : Job table058 :=
  ⟨Adaptive.basis0212, some columns058_041, values058% Adaptive.basis0212, 0, (0,0,1), 331508590681572574142205, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0068 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0068 = true := by decide +kernel

def job058_0069 : Job table058 :=
  ⟨Adaptive.basis0121, some columns058_042, values058% Adaptive.basis0121, 0, (0,0,1), 748421357392602561380994, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0069 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0069 = true := by decide +kernel

def job058_0070 : Job table058 :=
  ⟨Adaptive.basis0486, some columns058_043, values058% Adaptive.basis0486, 0, (0,0,1), 993216790580436560105162, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0070 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0070 = true := by decide +kernel

def job058_0071 : Job table058 :=
  ⟨Adaptive.basis0559, some columns058_044, values058% Adaptive.basis0559, 0, (0,0,1), 1321063804496005462788363, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0071 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0071 = true := by decide +kernel


end Stage7C.Sign
