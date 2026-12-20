import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignColumns065011
import Stage7CClosure.SignColumns065012
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0162 : Job table065 :=
  ⟨radial0056, some columns065_045, values065% radial0056, 0, (0,0,1), 5609677237753913502083603, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0162 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0162 = true := by decide +kernel

def job065_0163 : Job table065 :=
  ⟨radial0100, some columns065_045, values065% radial0100, 0, (0,0,1), 546916941221920851350842, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0163 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0163 = true := by decide +kernel

def job065_0164 : Job table065 :=
  ⟨radial0038, some columns065_046, values065% radial0038, 0, (0,0,1), 9139418336991993205955299, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0164 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0164 = true := by decide +kernel

def job065_0165 : Job table065 :=
  ⟨Adaptive.basis0553, some columns065_047, values065% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0165 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0165 = true := by decide +kernel

def job065_0166 : Job table065 :=
  ⟨Adaptive.basis0554, some columns065_048, values065% Adaptive.basis0554, 0, (0,0,1), 1340430736580263556765013, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0166 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0166 = true := by decide +kernel

def job065_0167 : Job table065 :=
  ⟨radial0076, some columns065_049, values065% radial0076, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0167 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0167 = true := by decide +kernel


end Stage7C.Sign
