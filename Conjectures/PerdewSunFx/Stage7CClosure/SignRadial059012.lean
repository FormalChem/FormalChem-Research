import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns059000
import Stage7CClosure.SignColumns059011
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0072 : Job table059 :=
  ⟨Adaptive.basis0559, some columns059_044, values059% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0072 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0072 = true := by decide +kernel

def job059_0073 : Job table059 :=
  ⟨Adaptive.basis0342, some columns059_045, values059% Adaptive.basis0342, 0, (0,0,1), 307848651097615969324332, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0073 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0073 = true := by decide +kernel

def job059_0074 : Job table059 :=
  ⟨Adaptive.basis0487, some columns059_046, values059% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0074 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0074 = true := by decide +kernel

def job059_0075 : Job table059 :=
  ⟨Adaptive.basis0561, some columns059_000, values059% Adaptive.basis0561, 0, (0,0,1), 693912883519215874474031, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0075 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0075 = true := by decide +kernel

def job059_0076 : Job table059 :=
  ⟨Adaptive.basis0626, some columns059_000, values059% Adaptive.basis0626, 0, (0,0,1), 1334035865301377578871466, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0076 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0076 = true := by decide +kernel

def job059_0077 : Job table059 :=
  ⟨Adaptive.basis0627, some columns059_000, values059% Adaptive.basis0627, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice059_000_0, false)]⟩
theorem ok059_0077 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0077 = true := by decide +kernel


end Stage7C.Sign
