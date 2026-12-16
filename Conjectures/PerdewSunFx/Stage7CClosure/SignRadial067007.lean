import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns067002
import Stage7CClosure.SignWindows067000
import Stage7CClosure.SignWindows067001
import Stage7CClosure.SignWindows067002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0042 : Job table067 :=
  ⟨radial0067, some columns067_008, values067% radial0067, 0, (0,0,1), 351638251965640260305853780, 1919, [(slice067_001_0, true)]⟩
theorem ok067_0042 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0042 = true := by decide +kernel

def job067_0043 : Job table067 :=
  ⟨radial0068, some columns067_008, values067% radial0068, 0, (0,0,1), 156890320072075061586029947, 1920, [(slice067_001_0, true)]⟩
theorem ok067_0043 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0043 = true := by decide +kernel

def job067_0044 : Job table067 :=
  ⟨radial0084, some columns067_008, values067% radial0084, 0, (0,0,1), 115424036991165642008087568, 1921, [(slice067_000_1, true), (slice067_002_0, false)]⟩
theorem ok067_0044 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0044 = true := by decide +kernel

def job067_0045 : Job table067 :=
  ⟨radial0085, some columns067_008, values067% radial0085, 0, (0,0,1), 51282173328787850037017964, 1922, [(slice067_000_1, true), (slice067_002_0, false)]⟩
theorem ok067_0045 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0045 = true := by decide +kernel

def job067_0046 : Job table067 :=
  ⟨radial0069, some columns067_008, values067% radial0069, 0, (0,0,1), 55374021642888892924031906, 1922, [(slice067_000_0, true), (slice067_002_0, false)]⟩
theorem ok067_0046 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0046 = true := by decide +kernel

def job067_0047 : Job table067 :=
  ⟨radial0070, some columns067_008, values067% radial0070, 0, (0,0,1), 59737970047455591918164064, 1923, [(slice067_000_0, false), (slice067_002_0, false)]⟩
theorem ok067_0047 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0047 = true := by decide +kernel


end Stage7C.Sign
