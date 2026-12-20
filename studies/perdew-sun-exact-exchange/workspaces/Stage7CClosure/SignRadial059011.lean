import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis002
import Stage7CClosure.SignColumns059009
import Stage7CClosure.SignColumns059010
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0066 : Job table059 :=
  ⟨radial0016, some columns059_039, values059% radial0016, 0, (0,0,1), 262389782025163581523861, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0066 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0066 = true := by decide +kernel

def job059_0067 : Job table059 :=
  ⟨radial0017, some columns059_040, values059% radial0017, 0, (0,0,1), 345495598081786697071676, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0067 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0067 = true := by decide +kernel

def job059_0068 : Job table059 :=
  ⟨Adaptive.basis0624, some columns059_040, values059% Adaptive.basis0624, 0, (0,0,1), 379270184167111044584367, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0068 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0068 = true := by decide +kernel

def job059_0069 : Job table059 :=
  ⟨Adaptive.basis0625, some columns059_041, values059% Adaptive.basis0625, 0, (0,0,1), 811000279961334718417215, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0069 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0069 = true := by decide +kernel

def job059_0070 : Job table059 :=
  ⟨Adaptive.basis0121, some columns059_042, values059% Adaptive.basis0121, 0, (0,0,1), 1274650563247021082963044, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0070 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0070 = true := by decide +kernel

def job059_0071 : Job table059 :=
  ⟨Adaptive.basis0486, some columns059_043, values059% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0071 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0071 = true := by decide +kernel


end Stage7C.Sign
