import Stage7CClosure.AdaptiveBasis016
import Stage7CClosure.AdaptiveBasis056
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis103
import Stage7CClosure.SignBasis002
import Stage7CClosure.SignColumns058009
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0060 : Job table058 :=
  ⟨Adaptive.basis0553, some columns058_037, values058% Adaptive.basis0553, 0, (0,0,1), 585635403404780427093228, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0060 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0060 = true := by decide +kernel

def job058_0061 : Job table058 :=
  ⟨Adaptive.basis0622, some columns058_038, values058% Adaptive.basis0622, 0, (0,0,1), 1340430736580263556765013, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0061 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0061 = true := by decide +kernel

def job058_0062 : Job table058 :=
  ⟨Adaptive.basis0338, some columns058_038, values058% Adaptive.basis0338, 0, (0,0,1), 1340184779992614096076799, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0062 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0062 = true := by decide +kernel

def job058_0063 : Job table058 :=
  ⟨Adaptive.basis0097, some columns058_038, values058% Adaptive.basis0097, 0, (0,0,1), 149325002579086147739083, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0063 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0063 = true := by decide +kernel

def job058_0064 : Job table058 :=
  ⟨Adaptive.basis0339, some columns058_039, values058% Adaptive.basis0339, 0, (0,0,1), 252420847451400541273216, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0064 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0064 = true := by decide +kernel

def job058_0065 : Job table058 :=
  ⟨radial0016, some columns058_039, values058% radial0016, 0, (0,0,1), 651503326097961977255516, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0065 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0065 = true := by decide +kernel


end Stage7C.Sign
