import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns058000
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0000 : Job table058 :=
  ⟨Adaptive.basis0000, some columns058_000, values058% Adaptive.basis0000, 0, (0,0,1), 91475821491586967040940882914063, 126, [(slice058_000_0, false)]⟩
theorem ok058_0000 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0000 = true := by decide +kernel

def job058_0001 : Job table058 :=
  ⟨Adaptive.basis0001, some columns058_000, values058% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice058_000_0, false)]⟩
theorem ok058_0001 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0001 = true := by decide +kernel

def job058_0002 : Job table058 :=
  ⟨Adaptive.basis0223, some columns058_000, values058% Adaptive.basis0223, 0, (0,0,1), 91288934232694442418892388564390, 126, [(slice058_000_0, false)]⟩
theorem ok058_0002 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0002 = true := by decide +kernel

def job058_0003 : Job table058 :=
  ⟨Adaptive.basis0027, some columns058_000, values058% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice058_000_0, false)]⟩
theorem ok058_0003 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0003 = true := by decide +kernel

def job058_0004 : Job table058 :=
  ⟨Adaptive.basis0002, some columns058_000, values058% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice058_000_0, false)]⟩
theorem ok058_0004 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0004 = true := by decide +kernel

def job058_0005 : Job table058 :=
  ⟨Adaptive.basis0003, some columns058_000, values058% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice058_000_0, false)]⟩
theorem ok058_0005 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0005 = true := by decide +kernel


end Stage7C.Sign
