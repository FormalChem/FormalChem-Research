import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis031
import Stage7CClosure.AdaptiveBasis032
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.SignColumns058008
import Stage7CClosure.SignColumns058009
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0054 : Job table058 :=
  ⟨Adaptive.basis0191, some columns058_032, values058% Adaptive.basis0191, 0, (0,0,1), 35068591548619509551384375, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0054 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0054 = true := by decide +kernel

def job058_0055 : Job table058 :=
  ⟨Adaptive.basis0551, some columns058_033, values058% Adaptive.basis0551, 0, (0,0,1), 52761861879461751712389278, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0055 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0055 = true := by decide +kernel

def job058_0056 : Job table058 :=
  ⟨Adaptive.basis0552, some columns058_034, values058% Adaptive.basis0552, 0, (0,0,1), 43436954559902104643069542, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0056 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0056 = true := by decide +kernel

def job058_0057 : Job table058 :=
  ⟨Adaptive.basis0193, some columns058_035, values058% Adaptive.basis0193, 0, (0,0,1), 10206842211569128685594214, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0057 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0057 = true := by decide +kernel

def job058_0058 : Job table058 :=
  ⟨Adaptive.basis0017, some columns058_036, values058% Adaptive.basis0017, 0, (0,0,1), 1899314124485884696225382, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0058 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0058 = true := by decide +kernel

def job058_0059 : Job table058 :=
  ⟨Adaptive.basis0461, some columns058_036, values058% Adaptive.basis0461, 0, (0,0,1), 1353983431480104161845130, 1988, [(slice058_000_0, false)]⟩
theorem ok058_0059 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0059 = true := by decide +kernel


end Stage7C.Sign
