import Stage7CClosure.SignBasis001
import Stage7CClosure.SignBasis002
import Stage7CClosure.SignColumns059006
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0042 : Job table059 :=
  ⟨radial0008, some columns059_024, values059% radial0008, 0, (0,0,1), 53834236878876073582551157, 1967, [(slice059_000_0, false)]⟩
theorem ok059_0042 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0042 = true := by decide +kernel

def job059_0043 : Job table059 :=
  ⟨radial0009, some columns059_024, values059% radial0009, 0, (0,0,1), 58187590053512366901731478, 1970, [(slice059_000_0, false)]⟩
theorem ok059_0043 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0043 = true := by decide +kernel

def job059_0044 : Job table059 :=
  ⟨radial0010, some columns059_025, values059% radial0010, 0, (0,0,1), 50743444895257615350878259, 1972, [(slice059_000_0, false)]⟩
theorem ok059_0044 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0044 = true := by decide +kernel

def job059_0045 : Job table059 :=
  ⟨radial0011, some columns059_025, values059% radial0011, 0, (0,0,1), 68153432536834923631153255, 1974, [(slice059_000_0, false)]⟩
theorem ok059_0045 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0045 = true := by decide +kernel

def job059_0046 : Job table059 :=
  ⟨radial0012, some columns059_025, values059% radial0012, 0, (0,0,1), 80048039869988306456585974, 1976, [(slice059_000_0, false)]⟩
theorem ok059_0046 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0046 = true := by decide +kernel

def job059_0047 : Job table059 :=
  ⟨radial0013, some columns059_026, values059% radial0013, 0, (0,0,1), 77937593306910945359407573, 1978, [(slice059_000_0, false)]⟩
theorem ok059_0047 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0047 = true := by decide +kernel


end Stage7C.Sign
