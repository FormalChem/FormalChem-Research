import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns058000
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0084 : Job table058 :=
  ⟨Adaptive.basis0491, some columns058_000, values058% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice058_000_0, false)]⟩
theorem ok058_0084 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0084 = true := by decide +kernel

def job058_0085 : Job table058 :=
  ⟨Adaptive.basis0222, some columns058_000, values058% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice058_000_0, false)]⟩
theorem ok058_0085 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0085 = true := by decide +kernel

def job058_0086 : Job table058 :=
  ⟨Adaptive.basis0132, some columns058_000, values058% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice058_000_0, false)]⟩
theorem ok058_0086 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0086 = true := by decide +kernel

def job058_0087 : Job table058 :=
  ⟨Adaptive.basis0133, some columns058_000, values058% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice058_000_0, false)]⟩
theorem ok058_0087 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0087 = true := by decide +kernel

def job058_0088 : Job table058 :=
  ⟨Adaptive.basis0346, some columns058_000, values058% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice058_000_0, false)]⟩
theorem ok058_0088 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0088 = true := by decide +kernel

def job058_0089 : Job table058 :=
  ⟨Adaptive.basis0134, some columns058_000, values058% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice058_000_0, false)]⟩
theorem ok058_0089 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0089 = true := by decide +kernel


end Stage7C.Sign
