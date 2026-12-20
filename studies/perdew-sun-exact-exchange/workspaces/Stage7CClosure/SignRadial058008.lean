import Stage7CClosure.AdaptiveBasis031
import Stage7CClosure.AdaptiveBasis053
import Stage7CClosure.AdaptiveBasis054
import Stage7CClosure.SignBasis002
import Stage7CClosure.SignColumns058006
import Stage7CClosure.SignColumns058007
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0048 : Job table058 :=
  ⟨radial0015, some columns058_027, values058% radial0015, 0, (0,0,1), 94715979918797417755177867, 1982, [(slice058_000_0, false)]⟩
theorem ok058_0048 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0048 = true := by decide +kernel

def job058_0049 : Job table058 :=
  ⟨Adaptive.basis0323, some columns058_027, values058% Adaptive.basis0323, 0, (0,0,1), 27001926666499845985272878, 1984, [(slice058_000_0, false)]⟩
theorem ok058_0049 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0049 = true := by decide +kernel

def job058_0050 : Job table058 :=
  ⟨Adaptive.basis0324, some columns058_028, values058% Adaptive.basis0324, 0, (0,0,1), 69355349790184349582884737, 1987, [(slice058_000_0, false)]⟩
theorem ok058_0050 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0050 = true := by decide +kernel

def job058_0051 : Job table058 :=
  ⟨Adaptive.basis0325, some columns058_029, values058% Adaptive.basis0325, 0, (0,0,1), 97053884072292271008201681, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0051 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0051 = true := by decide +kernel

def job058_0052 : Job table058 :=
  ⟨Adaptive.basis0326, some columns058_030, values058% Adaptive.basis0326, 0, (0,0,1), 98267984364000602225259389, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0052 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0052 = true := by decide +kernel

def job058_0053 : Job table058 :=
  ⟨Adaptive.basis0190, some columns058_031, values058% Adaptive.basis0190, 0, (0,0,1), 41188668270832663663333421, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0053 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0053 = true := by decide +kernel


end Stage7C.Sign
