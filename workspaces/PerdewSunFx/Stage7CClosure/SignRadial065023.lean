import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns065007
import Stage7CClosure.SignColumns065008
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0138 : Job table065 :=
  ⟨Adaptive.basis0609, some columns065_031, values065% Adaptive.basis0609, 0, (0,0,1), 74726278014179135217529498, 1985, [(slice065_000_0, false)]⟩
theorem ok065_0138 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0138 = true := by decide +kernel

def job065_0139 : Job table065 :=
  ⟨Adaptive.basis0610, some columns065_031, values065% Adaptive.basis0610, 0, (0,0,1), 77704806071441036617384725, 1985, [(slice065_000_0, false)]⟩
theorem ok065_0139 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0139 = true := by decide +kernel

def job065_0140 : Job table065 :=
  ⟨Adaptive.basis0611, some columns065_032, values065% Adaptive.basis0611, 0, (0,0,1), 69723116314573371553130634, 1986, [(slice065_000_0, false)]⟩
theorem ok065_0140 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0140 = true := by decide +kernel

def job065_0141 : Job table065 :=
  ⟨Adaptive.basis0612, some columns065_032, values065% Adaptive.basis0612, 0, (0,0,1), 68221945590789264344650478, 1987, [(slice065_000_0, false)]⟩
theorem ok065_0141 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0141 = true := by decide +kernel

def job065_0142 : Job table065 :=
  ⟨Adaptive.basis0613, some columns065_033, values065% Adaptive.basis0613, 0, (0,0,1), 86637828627676383195608048, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0142 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0142 = true := by decide +kernel

def job065_0143 : Job table065 :=
  ⟨radial0093, some columns065_033, values065% radial0093, 0, (0,0,1), 90589223362997653612978773, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0143 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0143 = true := by decide +kernel


end Stage7C.Sign
