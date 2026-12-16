import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.SignColumns065004
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0078 : Job table065 :=
  ⟨Adaptive.basis0260, some columns065_017, values065% Adaptive.basis0260, 0, (0,0,1), 64285511890492692140032490, 1946, [(slice065_000_0, false)]⟩
theorem ok065_0078 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0078 = true := by decide +kernel

def job065_0079 : Job table065 :=
  ⟨Adaptive.basis0261, some columns065_017, values065% Adaptive.basis0261, 0, (0,0,1), 67909054920175353377138952, 1947, [(slice065_000_0, false)]⟩
theorem ok065_0079 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0079 = true := by decide +kernel

def job065_0080 : Job table065 :=
  ⟨Adaptive.basis0262, some columns065_018, values065% Adaptive.basis0262, 0, (0,0,1), 55064284705125613044286520, 1948, [(slice065_000_0, false)]⟩
theorem ok065_0080 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0080 = true := by decide +kernel

def job065_0081 : Job table065 :=
  ⟨Adaptive.basis0263, some columns065_018, values065% Adaptive.basis0263, 0, (0,0,1), 62392522962720433215608690, 1948, [(slice065_000_0, false)]⟩
theorem ok065_0081 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0081 = true := by decide +kernel

def job065_0082 : Job table065 :=
  ⟨Adaptive.basis0264, some columns065_019, values065% Adaptive.basis0264, 0, (0,0,1), 68202961888088596833766953, 1949, [(slice065_000_0, false)]⟩
theorem ok065_0082 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0082 = true := by decide +kernel

def job065_0083 : Job table065 :=
  ⟨Adaptive.basis0265, some columns065_019, values065% Adaptive.basis0265, 0, (0,0,1), 76777402476347983643614930, 1950, [(slice065_000_0, false)]⟩
theorem ok065_0083 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0083 = true := by decide +kernel


end Stage7C.Sign
