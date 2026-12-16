import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.SignColumns065003
import Stage7CClosure.SignColumns065004
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0072 : Job table065 :=
  ⟨Adaptive.basis0254, some columns065_015, values065% Adaptive.basis0254, 0, (0,0,1), 63309946216585189734592585, 1942, [(slice065_000_0, false)]⟩
theorem ok065_0072 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0072 = true := by decide +kernel

def job065_0073 : Job table065 :=
  ⟨Adaptive.basis0255, some columns065_015, values065% Adaptive.basis0255, 0, (0,0,1), 78072552367521368611027498, 1942, [(slice065_000_0, false)]⟩
theorem ok065_0073 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0073 = true := by decide +kernel

def job065_0074 : Job table065 :=
  ⟨Adaptive.basis0256, some columns065_016, values065% Adaptive.basis0256, 0, (0,0,1), 80421664334575351241044061, 1943, [(slice065_000_0, false)]⟩
theorem ok065_0074 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0074 = true := by decide +kernel

def job065_0075 : Job table065 :=
  ⟨Adaptive.basis0257, some columns065_016, values065% Adaptive.basis0257, 0, (0,0,1), 63451910449810654851040050, 1944, [(slice065_000_0, false)]⟩
theorem ok065_0075 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0075 = true := by decide +kernel

def job065_0076 : Job table065 :=
  ⟨Adaptive.basis0258, some columns065_016, values065% Adaptive.basis0258, 0, (0,0,1), 64450828572408499887401831, 1945, [(slice065_000_0, false)]⟩
theorem ok065_0076 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0076 = true := by decide +kernel

def job065_0077 : Job table065 :=
  ⟨Adaptive.basis0259, some columns065_016, values065% Adaptive.basis0259, 0, (0,0,1), 64927447180038892938670632, 1946, [(slice065_000_0, false)]⟩
theorem ok065_0077 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0077 = true := by decide +kernel


end Stage7C.Sign
