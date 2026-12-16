import Stage7CClosure.AdaptiveBasis008
import Stage7CClosure.AdaptiveBasis009
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns058003
import Stage7CClosure.SignColumns058004
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0030 : Job table058 :=
  ⟨radial0002, some columns058_013, values058% radial0002, 0, (0,0,1), 11076571598378020858489333, 1938, [(slice058_000_0, false)]⟩
theorem ok058_0030 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0030 = true := by decide +kernel

def job058_0031 : Job table058 :=
  ⟨radial0003, some columns058_014, values058% radial0003, 0, (0,0,1), 41983735586058458282074918, 1941, [(slice058_000_0, false)]⟩
theorem ok058_0031 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0031 = true := by decide +kernel

def job058_0032 : Job table058 :=
  ⟨Adaptive.basis0053, some columns058_015, values058% Adaptive.basis0053, 0, (0,0,1), 35107000965166848027719242, 1944, [(slice058_000_0, false)]⟩
theorem ok058_0032 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0032 = true := by decide +kernel

def job058_0033 : Job table058 :=
  ⟨Adaptive.basis0054, some columns058_016, values058% Adaptive.basis0054, 0, (0,0,1), 17185530633016136046736247, 1947, [(slice058_000_0, false)]⟩
theorem ok058_0033 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0033 = true := by decide +kernel

def job058_0034 : Job table058 :=
  ⟨Adaptive.basis0055, some columns058_017, values058% Adaptive.basis0055, 0, (0,0,1), 54690955521495653496031056, 1950, [(slice058_000_0, false)]⟩
theorem ok058_0034 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0034 = true := by decide +kernel

def job058_0035 : Job table058 :=
  ⟨Adaptive.basis0056, some columns058_018, values058% Adaptive.basis0056, 0, (0,0,1), 63317632053512588662497092, 1953, [(slice058_000_0, false)]⟩
theorem ok058_0035 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0035 = true := by decide +kernel


end Stage7C.Sign
