import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.SignColumns065004
import Stage7CClosure.SignColumns065005
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0084 : Job table065 :=
  ⟨Adaptive.basis0266, some columns065_019, values065% Adaptive.basis0266, 0, (0,0,1), 83642338168576683687363134, 1951, [(slice065_000_0, false)]⟩
theorem ok065_0084 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0084 = true := by decide +kernel

def job065_0085 : Job table065 :=
  ⟨Adaptive.basis0267, some columns065_020, values065% Adaptive.basis0267, 0, (0,0,1), 86778607489904374948065055, 1951, [(slice065_000_0, false)]⟩
theorem ok065_0085 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0085 = true := by decide +kernel

def job065_0086 : Job table065 :=
  ⟨Adaptive.basis0268, some columns065_020, values065% Adaptive.basis0268, 0, (0,0,1), 94464917971041592301477245, 1952, [(slice065_000_0, false)]⟩
theorem ok065_0086 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0086 = true := by decide +kernel

def job065_0087 : Job table065 :=
  ⟨Adaptive.basis0403, some columns065_020, values065% Adaptive.basis0403, 0, (0,0,1), 93474731656695458423456464, 1953, [(slice065_000_0, false)]⟩
theorem ok065_0087 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0087 = true := by decide +kernel

def job065_0088 : Job table065 :=
  ⟨Adaptive.basis0404, some columns065_020, values065% Adaptive.basis0404, 0, (0,0,1), 89705167184533180447312807, 1953, [(slice065_000_0, false)]⟩
theorem ok065_0088 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0088 = true := by decide +kernel

def job065_0089 : Job table065 :=
  ⟨Adaptive.basis0270, some columns065_021, values065% Adaptive.basis0270, 0, (0,0,1), 84348562073498901339051966, 1954, [(slice065_000_0, false)]⟩
theorem ok065_0089 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0089 = true := by decide +kernel


end Stage7C.Sign
