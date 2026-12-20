import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns065000
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0000 : Job table065 :=
  ⟨Adaptive.basis0000, some columns065_000, values065% Adaptive.basis0000, 0, (0,0,1), 91475821491586967040940882914063, 126, [(slice065_000_0, false)]⟩
theorem ok065_0000 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0000 = true := by decide +kernel

def job065_0001 : Job table065 :=
  ⟨Adaptive.basis0001, some columns065_000, values065% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice065_000_0, false)]⟩
theorem ok065_0001 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0001 = true := by decide +kernel

def job065_0002 : Job table065 :=
  ⟨Adaptive.basis0223, some columns065_000, values065% Adaptive.basis0223, 0, (0,0,1), 91288934232694442418892388564390, 126, [(slice065_000_0, false)]⟩
theorem ok065_0002 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0002 = true := by decide +kernel

def job065_0003 : Job table065 :=
  ⟨Adaptive.basis0027, some columns065_000, values065% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice065_000_0, false)]⟩
theorem ok065_0003 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0003 = true := by decide +kernel

def job065_0004 : Job table065 :=
  ⟨Adaptive.basis0002, some columns065_000, values065% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice065_000_0, false)]⟩
theorem ok065_0004 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0004 = true := by decide +kernel

def job065_0005 : Job table065 :=
  ⟨Adaptive.basis0003, some columns065_000, values065% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice065_000_0, false)]⟩
theorem ok065_0005 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0005 = true := by decide +kernel


end Stage7C.Sign
