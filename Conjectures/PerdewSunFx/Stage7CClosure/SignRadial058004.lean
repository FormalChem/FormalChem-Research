import Stage7CClosure.AdaptiveBasis007
import Stage7CClosure.AdaptiveBasis008
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns058002
import Stage7CClosure.SignColumns058003
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0024 : Job table058 :=
  ⟨Adaptive.basis0236, some columns058_009, values058% Adaptive.basis0236, 0, (0,0,1), 84441071958047805438135459, 1927, [(slice058_000_0, true)]⟩
theorem ok058_0024 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0024 = true := by decide +kernel

def job058_0025 : Job table058 :=
  ⟨radial0001, some columns058_010, values058% radial0001, 0, (0,0,1), 79023187203806857973153081, 1929, [(slice058_000_0, false)]⟩
theorem ok058_0025 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0025 = true := by decide +kernel

def job058_0026 : Job table058 :=
  ⟨Adaptive.basis0143, some columns058_010, values058% Adaptive.basis0143, 0, (0,0,1), 78483002121853046278081444, 1931, [(slice058_000_0, false)]⟩
theorem ok058_0026 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0026 = true := by decide +kernel

def job058_0027 : Job table058 :=
  ⟨Adaptive.basis0144, some columns058_011, values058% Adaptive.basis0144, 0, (0,0,1), 83025667953225044833648222, 1933, [(slice058_000_0, false)]⟩
theorem ok058_0027 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0027 = true := by decide +kernel

def job058_0028 : Job table058 :=
  ⟨Adaptive.basis0047, some columns058_012, values058% Adaptive.basis0047, 0, (0,0,1), 85648544255777861547383812, 1934, [(slice058_000_0, false)]⟩
theorem ok058_0028 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0028 = true := by decide +kernel

def job058_0029 : Job table058 :=
  ⟨Adaptive.basis0048, some columns058_013, values058% Adaptive.basis0048, 0, (0,0,1), 92700852340322742181449141, 1936, [(slice058_000_0, false)]⟩
theorem ok058_0029 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0029 = true := by decide +kernel


end Stage7C.Sign
