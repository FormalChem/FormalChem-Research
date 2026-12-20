import Stage7CClosure.SignBasis008
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignColumns065001
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0030 : Job table065 :=
  ⟨radial0079, some columns065_005, values065% radial0079, 0, (0,0,1), 2388007004314984027469284782, 1903, [(slice065_000_0, true)]⟩
theorem ok065_0030 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0030 = true := by decide +kernel

def job065_0031 : Job table065 :=
  ⟨radial0080, some columns065_005, values065% radial0080, 0, (0,0,1), 2097787289022882297434110893, 1906, [(slice065_000_0, false)]⟩
theorem ok065_0031 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0031 = true := by decide +kernel

def job065_0032 : Job table065 :=
  ⟨radial0081, some columns065_005, values065% radial0081, 0, (0,0,1), 1715186870734935984023296479, 1908, [(slice065_000_0, false)]⟩
theorem ok065_0032 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0032 = true := by decide +kernel

def job065_0033 : Job table065 :=
  ⟨radial0065, some columns065_006, values065% radial0065, 0, (0,0,1), 1063457782254215749363828666, 1910, [(slice065_000_0, false)]⟩
theorem ok065_0033 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0033 = true := by decide +kernel

def job065_0034 : Job table065 :=
  ⟨radial0066, some columns065_006, values065% radial0066, 0, (0,0,1), 905223672143530321469612326, 1913, [(slice065_000_0, false)]⟩
theorem ok065_0034 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0034 = true := by decide +kernel

def job065_0035 : Job table065 :=
  ⟨radial0048, some columns065_007, values065% radial0048, 0, (0,0,1), 593535208809187350622977946, 1915, [(slice065_000_0, false)]⟩
theorem ok065_0035 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0035 = true := by decide +kernel


end Stage7C.Sign
