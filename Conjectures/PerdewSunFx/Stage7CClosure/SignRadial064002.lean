import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignColumns064000
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0012 : Job table064 :=
  ⟨Adaptive.basis0009, some columns064_000, values064% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice064_001_0, true)]⟩
theorem ok064_0012 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0012 = true := by decide +kernel

def job064_0013 : Job table064 :=
  ⟨radial0059, some columns064_001, values064% radial0059, 0, (0,0,1), 276179493549387868857036121465, 1409, [(slice064_001_0, true)]⟩
theorem ok064_0013 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0013 = true := by decide +kernel

def job064_0014 : Job table064 :=
  ⟨radial0000, some columns064_001, values064% radial0000, 0, (0,0,1), 70770899519876610599224345472, 1435, [(slice064_001_0, true)]⟩
theorem ok064_0014 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0014 = true := by decide +kernel

def job064_0015 : Job table064 :=
  ⟨radial0060, some columns064_001, values064% radial0060, 0, (0,0,1), 179640152181504741669279605691, 1461, [(slice064_001_0, false)]⟩
theorem ok064_0015 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0015 = true := by decide +kernel

def job064_0016 : Job table064 :=
  ⟨radial0061, some columns064_001, values064% radial0061, 0, (0,0,1), 210792097765210248038064946632, 1477, [(slice064_001_0, false)]⟩
theorem ok064_0016 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0016 = true := by decide +kernel

def job064_0017 : Job table064 :=
  ⟨Adaptive.basis0010, some columns064_001, values064% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice064_001_0, false)]⟩
theorem ok064_0017 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0017 = true := by decide +kernel


end Stage7C.Sign
