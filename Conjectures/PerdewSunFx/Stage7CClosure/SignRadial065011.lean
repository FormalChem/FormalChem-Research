import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.SignColumns065003
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0066 : Job table065 :=
  ⟨Adaptive.basis0148, some columns065_014, values065% Adaptive.basis0148, 0, (0,0,1), 15223069570895029050461860, 1937, [(slice065_000_0, false)]⟩
theorem ok065_0066 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0066 = true := by decide +kernel

def job065_0067 : Job table065 :=
  ⟨Adaptive.basis0249, some columns065_014, values065% Adaptive.basis0249, 0, (0,0,1), 29416548149095432367707286, 1938, [(slice065_000_0, false)]⟩
theorem ok065_0067 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0067 = true := by decide +kernel

def job065_0068 : Job table065 :=
  ⟨Adaptive.basis0250, some columns065_014, values065% Adaptive.basis0250, 0, (0,0,1), 40094743057534945847813302, 1939, [(slice065_000_0, false)]⟩
theorem ok065_0068 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0068 = true := by decide +kernel

def job065_0069 : Job table065 :=
  ⟨Adaptive.basis0251, some columns065_014, values065% Adaptive.basis0251, 0, (0,0,1), 49895421497047627939232667, 1939, [(slice065_000_0, false)]⟩
theorem ok065_0069 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0069 = true := by decide +kernel

def job065_0070 : Job table065 :=
  ⟨Adaptive.basis0252, some columns065_015, values065% Adaptive.basis0252, 0, (0,0,1), 58745712120758668202595004, 1940, [(slice065_000_0, false)]⟩
theorem ok065_0070 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0070 = true := by decide +kernel

def job065_0071 : Job table065 :=
  ⟨Adaptive.basis0253, some columns065_015, values065% Adaptive.basis0253, 0, (0,0,1), 69362964485320558391364694, 1941, [(slice065_000_0, false)]⟩
theorem ok065_0071 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0071 = true := by decide +kernel


end Stage7C.Sign
