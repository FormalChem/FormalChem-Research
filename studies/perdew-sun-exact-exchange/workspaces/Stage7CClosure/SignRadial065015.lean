import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.SignColumns065005
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0090 : Job table065 :=
  ⟨Adaptive.basis0271, some columns065_021, values065% Adaptive.basis0271, 0, (0,0,1), 81994352404461454999894980, 1955, [(slice065_000_0, false)]⟩
theorem ok065_0090 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0090 = true := by decide +kernel

def job065_0091 : Job table065 :=
  ⟨Adaptive.basis0272, some columns065_021, values065% Adaptive.basis0272, 0, (0,0,1), 79585728084722499376631114, 1955, [(slice065_000_0, false)]⟩
theorem ok065_0091 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0091 = true := by decide +kernel

def job065_0092 : Job table065 :=
  ⟨Adaptive.basis0273, some columns065_022, values065% Adaptive.basis0273, 0, (0,0,1), 75674568389085031663265375, 1956, [(slice065_000_0, false)]⟩
theorem ok065_0092 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0092 = true := by decide +kernel

def job065_0093 : Job table065 :=
  ⟨Adaptive.basis0155, some columns065_022, values065% Adaptive.basis0155, 0, (0,0,1), 74423723502967866218406606, 1957, [(slice065_000_0, false)]⟩
theorem ok065_0093 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0093 = true := by decide +kernel

def job065_0094 : Job table065 :=
  ⟨Adaptive.basis0156, some columns065_023, values065% Adaptive.basis0156, 0, (0,0,1), 37982809079901117883591604, 1957, [(slice065_000_0, false)]⟩
theorem ok065_0094 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0094 = true := by decide +kernel

def job065_0095 : Job table065 :=
  ⟨Adaptive.basis0157, some columns065_023, values065% Adaptive.basis0157, 0, (0,0,1), 44389130244889321485452927, 1958, [(slice065_000_0, false)]⟩
theorem ok065_0095 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0095 = true := by decide +kernel


end Stage7C.Sign
