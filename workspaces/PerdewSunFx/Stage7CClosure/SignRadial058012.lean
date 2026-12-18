import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns058000
import Stage7CClosure.SignColumns058011
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0072 : Job table058 :=
  ⟨Adaptive.basis0560, some columns058_045, values058% Adaptive.basis0560, 0, (0,0,1), 1091334237055575545319977, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0072 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0072 = true := by decide +kernel

def job058_0073 : Job table058 :=
  ⟨radial0019, some columns058_046, values058% radial0019, 0, (0,0,1), 1336003518002573264377173, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0073 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0073 = true := by decide +kernel

def job058_0074 : Job table058 :=
  ⟨Adaptive.basis0487, some columns058_047, values058% Adaptive.basis0487, 0, (0,0,1), 1051964420220023986905519, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0074 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0074 = true := by decide +kernel

def job058_0075 : Job table058 :=
  ⟨Adaptive.basis0561, some columns058_000, values058% Adaptive.basis0561, 0, (0,0,1), 222599577863812251023454, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0075 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0075 = true := by decide +kernel

def job058_0076 : Job table058 :=
  ⟨Adaptive.basis0626, some columns058_000, values058% Adaptive.basis0626, 0, (0,0,1), 1334035865301377578871466, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0076 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0076 = true := by decide +kernel

def job058_0077 : Job table058 :=
  ⟨Adaptive.basis0627, some columns058_000, values058% Adaptive.basis0627, 0, (0,0,1), 748708541593991703005482, 1989, [(slice058_000_0, false)]⟩
theorem ok058_0077 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0077 = true := by decide +kernel


end Stage7C.Sign
