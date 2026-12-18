import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignColumns065000
import Stage7CClosure.SignColumns065013
import Stage7CClosure.SignColumns065014
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0174 : Job table065 :=
  ⟨Adaptive.basis0342, some columns065_055, values065% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0174 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0174 = true := by decide +kernel

def job065_0175 : Job table065 :=
  ⟨Adaptive.basis0487, some columns065_056, values065% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0175 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0175 = true := by decide +kernel

def job065_0176 : Job table065 :=
  ⟨radial0101, some columns065_000, values065% radial0101, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0176 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0176 = true := by decide +kernel

def job065_0177 : Job table065 :=
  ⟨radial0102, some columns065_000, values065% radial0102, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0177 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0177 = true := by decide +kernel

def job065_0178 : Job table065 :=
  ⟨Adaptive.basis0128, some columns065_000, values065% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice065_000_0, false)]⟩
theorem ok065_0178 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0178 = true := by decide +kernel

def job065_0179 : Job table065 :=
  ⟨Adaptive.basis0129, some columns065_000, values065% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice065_000_0, false)]⟩
theorem ok065_0179 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0179 = true := by decide +kernel


end Stage7C.Sign
