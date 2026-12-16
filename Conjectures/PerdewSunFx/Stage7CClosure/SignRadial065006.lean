import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns065001
import Stage7CClosure.SignColumns065002
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0036 : Job table065 :=
  ⟨radial0082, some columns065_007, values065% radial0082, 0, (0,0,1), 786039290508533895896628471, 1917, [(slice065_000_0, false)]⟩
theorem ok065_0036 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0036 = true := by decide +kernel

def job065_0037 : Job table065 :=
  ⟨radial0083, some columns065_008, values065% radial0083, 0, (0,0,1), 546628539585851233341080177, 1918, [(slice065_000_0, false)]⟩
theorem ok065_0037 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0037 = true := by decide +kernel

def job065_0038 : Job table065 :=
  ⟨radial0067, some columns065_008, values065% radial0067, 0, (0,0,1), 374317681669558136542232402, 1919, [(slice065_000_0, false)]⟩
theorem ok065_0038 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0038 = true := by decide +kernel

def job065_0039 : Job table065 :=
  ⟨radial0068, some columns065_008, values065% radial0068, 0, (0,0,1), 180903432028132395400433035, 1920, [(slice065_000_0, false)]⟩
theorem ok065_0039 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0039 = true := by decide +kernel

def job065_0040 : Job table065 :=
  ⟨radial0084, some columns065_008, values065% radial0084, 0, (0,0,1), 119621456176139999789130139, 1921, [(slice065_000_0, false)]⟩
theorem ok065_0040 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0040 = true := by decide +kernel

def job065_0041 : Job table065 :=
  ⟨radial0085, some columns065_008, values065% radial0085, 0, (0,0,1), 75945801256859782099643461, 1922, [(slice065_000_0, false)]⟩
theorem ok065_0041 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0041 = true := by decide +kernel


end Stage7C.Sign
