import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.SignColumns065007
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0120 : Job table065 :=
  ⟨Adaptive.basis0076, some columns065_029, values065% Adaptive.basis0076, 0, (0,0,1), 80900868683093031657991781, 1972, [(slice065_000_0, false)]⟩
theorem ok065_0120 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0120 = true := by decide +kernel

def job065_0121 : Job table065 :=
  ⟨Adaptive.basis0077, some columns065_029, values065% Adaptive.basis0077, 0, (0,0,1), 85914790393557587470210122, 1973, [(slice065_000_0, false)]⟩
theorem ok065_0121 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0121 = true := by decide +kernel

def job065_0122 : Job table065 :=
  ⟨Adaptive.basis0078, some columns065_029, values065% Adaptive.basis0078, 0, (0,0,1), 90353268552386457612450465, 1973, [(slice065_000_0, false)]⟩
theorem ok065_0122 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0122 = true := by decide +kernel

def job065_0123 : Job table065 :=
  ⟨Adaptive.basis0079, some columns065_029, values065% Adaptive.basis0079, 0, (0,0,1), 94276388646749062912878256, 1974, [(slice065_000_0, false)]⟩
theorem ok065_0123 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0123 = true := by decide +kernel

def job065_0124 : Job table065 :=
  ⟨Adaptive.basis0080, some columns065_029, values065% Adaptive.basis0080, 0, (0,0,1), 95522119535914588474460328, 1974, [(slice065_000_0, false)]⟩
theorem ok065_0124 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0124 = true := by decide +kernel

def job065_0125 : Job table065 :=
  ⟨Adaptive.basis0081, some columns065_029, values065% Adaptive.basis0081, 0, (0,0,1), 96017071068422254338453295, 1975, [(slice065_000_0, false)]⟩
theorem ok065_0125 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0125 = true := by decide +kernel


end Stage7C.Sign
