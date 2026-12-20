import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignColumns065002
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0048 : Job table065 :=
  ⟨Adaptive.basis0232, some columns065_009, values065% Adaptive.basis0232, 0, (0,0,1), 98564966648568430633543028, 1925, [(slice065_000_0, true)]⟩
theorem ok065_0048 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0048 = true := by decide +kernel

def job065_0049 : Job table065 :=
  ⟨Adaptive.basis0233, some columns065_010, values065% Adaptive.basis0233, 0, (0,0,1), 116545349920045647960419984, 1926, [(slice065_000_0, true)]⟩
theorem ok065_0049 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0049 = true := by decide +kernel

def job065_0050 : Job table065 :=
  ⟨Adaptive.basis0234, some columns065_010, values065% Adaptive.basis0234, 0, (0,0,1), 114518655702022818077390348, 1926, [(slice065_000_0, true)]⟩
theorem ok065_0050 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0050 = true := by decide +kernel

def job065_0051 : Job table065 :=
  ⟨Adaptive.basis0235, some columns065_010, values065% Adaptive.basis0235, 0, (0,0,1), 112172025509030845462014310, 1927, [(slice065_000_0, true)]⟩
theorem ok065_0051 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0051 = true := by decide +kernel

def job065_0052 : Job table065 :=
  ⟨Adaptive.basis0505, some columns065_010, values065% Adaptive.basis0505, 0, (0,0,1), 109357043353460882941261433, 1927, [(slice065_000_0, true)]⟩
theorem ok065_0052 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0052 = true := by decide +kernel

def job065_0053 : Job table065 :=
  ⟨Adaptive.basis0506, some columns065_010, values065% Adaptive.basis0506, 0, (0,0,1), 106522481368716014824766158, 1928, [(slice065_000_0, true)]⟩
theorem ok065_0053 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0053 = true := by decide +kernel


end Stage7C.Sign
