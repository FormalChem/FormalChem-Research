import Stage7CClosure.AdaptiveBasis009
import Stage7CClosure.AdaptiveBasis010
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignBasis001
import Stage7CClosure.SignColumns059004
import Stage7CClosure.SignColumns059005
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0036 : Job table059 :=
  ⟨Adaptive.basis0057, some columns059_019, values059% Adaptive.basis0057, 0, (0,0,1), 47328441143699604388087048, 1955, [(slice059_000_0, false)]⟩
theorem ok059_0036 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0036 = true := by decide +kernel

def job059_0037 : Job table059 :=
  ⟨radial0004, some columns059_020, values059% radial0004, 0, (0,0,1), 18097750555204068205440548, 1958, [(slice059_000_0, false)]⟩
theorem ok059_0037 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0037 = true := by decide +kernel

def job059_0038 : Job table059 :=
  ⟨radial0005, some columns059_021, values059% radial0005, 0, (0,0,1), 35063022000027040120261067, 1960, [(slice059_000_0, false)]⟩
theorem ok059_0038 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0038 = true := by decide +kernel

def job059_0039 : Job table059 :=
  ⟨radial0006, some columns059_022, values059% radial0006, 0, (0,0,1), 21407100333633592592718297, 1963, [(slice059_000_0, false)]⟩
theorem ok059_0039 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0039 = true := by decide +kernel

def job059_0040 : Job table059 :=
  ⟨Adaptive.basis0064, some columns059_023, values059% Adaptive.basis0064, 0, (0,0,1), 93814033492745816831501222, 1965, [(slice059_000_0, false)]⟩
theorem ok059_0040 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0040 = true := by decide +kernel

def job059_0041 : Job table059 :=
  ⟨Adaptive.basis0065, some columns059_023, values059% Adaptive.basis0065, 0, (0,0,1), 101356723270781130448750939, 1966, [(slice059_000_0, false)]⟩
theorem ok059_0041 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0041 = true := by decide +kernel


end Stage7C.Sign
