import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns058000
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0090 : Job table058 :=
  ⟨Adaptive.basis0135, some columns058_000, values058% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice058_000_0, false)]⟩
theorem ok058_0090 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0090 = true := by decide +kernel

def job058_0091 : Job table058 :=
  ⟨Adaptive.basis0492, some columns058_000, values058% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice058_000_0, false)]⟩
theorem ok058_0091 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0091 = true := by decide +kernel

def job058_0092 : Job table058 :=
  ⟨Adaptive.basis0136, some columns058_000, values058% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice058_000_0, false)]⟩
theorem ok058_0092 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0092 = true := by decide +kernel

def job058_0093 : Job table058 :=
  ⟨Adaptive.basis0137, some columns058_000, values058% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice058_000_0, false)]⟩
theorem ok058_0093 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0093 = true := by decide +kernel

def job058_0094 : Job table058 :=
  ⟨Adaptive.basis0138, some columns058_000, values058% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice058_000_0, false)]⟩
theorem ok058_0094 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0094 = true := by decide +kernel

def job058_0095 : Job table058 :=
  ⟨Adaptive.basis0347, some columns058_000, values058% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice058_000_0, false)]⟩
theorem ok058_0095 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0095 = true := by decide +kernel


end Stage7C.Sign
