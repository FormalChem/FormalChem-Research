import Stage7CClosure.AdaptiveBasis008
import Stage7CClosure.AdaptiveBasis009
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns059003
import Stage7CClosure.SignColumns059004
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0030 : Job table059 :=
  ⟨radial0002, some columns059_013, values059% radial0002, 0, (0,0,1), 1447140950680143680110543, 1938, [(slice059_000_0, false)]⟩
theorem ok059_0030 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0030 = true := by decide +kernel

def job059_0031 : Job table059 :=
  ⟨radial0003, some columns059_014, values059% radial0003, 0, (0,0,1), 36302038486868973514934032, 1941, [(slice059_000_0, false)]⟩
theorem ok059_0031 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0031 = true := by decide +kernel

def job059_0032 : Job table059 :=
  ⟨Adaptive.basis0053, some columns059_015, values059% Adaptive.basis0053, 0, (0,0,1), 27516890766589665140934617, 1944, [(slice059_000_0, false)]⟩
theorem ok059_0032 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0032 = true := by decide +kernel

def job059_0033 : Job table059 :=
  ⟨Adaptive.basis0054, some columns059_016, values059% Adaptive.basis0054, 0, (0,0,1), 9231007203407913340874690, 1947, [(slice059_000_0, false)]⟩
theorem ok059_0033 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0033 = true := by decide +kernel

def job059_0034 : Job table059 :=
  ⟨Adaptive.basis0055, some columns059_017, values059% Adaptive.basis0055, 0, (0,0,1), 49367210716148982461374312, 1950, [(slice059_000_0, false)]⟩
theorem ok059_0034 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0034 = true := by decide +kernel

def job059_0035 : Job table059 :=
  ⟨Adaptive.basis0056, some columns059_018, values059% Adaptive.basis0056, 0, (0,0,1), 58860356463482555745252134, 1953, [(slice059_000_0, false)]⟩
theorem ok059_0035 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0035 = true := by decide +kernel


end Stage7C.Sign
