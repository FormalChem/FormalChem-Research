import Stage7CClosure.AdaptiveBasis007
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.AdaptiveBasis083
import Stage7CClosure.SignColumns058001
import Stage7CClosure.SignColumns058002
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0018 : Job table058 :=
  ⟨Adaptive.basis0497, some columns058_005, values058% Adaptive.basis0497, 0, (0,0,1), 2034480320840365627233654443, 1900, [(slice058_000_0, false)]⟩
theorem ok058_0018 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0018 = true := by decide +kernel

def job058_0019 : Job table058 :=
  ⟨Adaptive.basis0498, some columns058_006, values058% Adaptive.basis0498, 0, (0,0,1), 579063209550904337314910756, 1910, [(slice058_000_0, true)]⟩
theorem ok058_0019 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0019 = true := by decide +kernel

def job058_0020 : Job table058 :=
  ⟨Adaptive.basis0042, some columns058_007, values058% Adaptive.basis0042, 0, (0,0,1), 183632894357077064130832581, 1919, [(slice058_000_0, true)]⟩
theorem ok058_0020 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0020 = true := by decide +kernel

def job058_0021 : Job table058 :=
  ⟨Adaptive.basis0140, some columns058_007, values058% Adaptive.basis0140, 0, (0,0,1), 59899305474841927118666234, 1921, [(slice058_000_0, true)]⟩
theorem ok058_0021 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0021 = true := by decide +kernel

def job058_0022 : Job table058 :=
  ⟨Adaptive.basis0043, some columns058_008, values058% Adaptive.basis0043, 0, (0,0,1), 36642639758143536801187202, 1923, [(slice058_000_0, true)]⟩
theorem ok058_0022 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0022 = true := by decide +kernel

def job058_0023 : Job table058 :=
  ⟨Adaptive.basis0044, some columns058_009, values058% Adaptive.basis0044, 0, (0,0,1), 86087023524181981077352125, 1925, [(slice058_000_0, true)]⟩
theorem ok058_0023 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0023 = true := by decide +kernel


end Stage7C.Sign
