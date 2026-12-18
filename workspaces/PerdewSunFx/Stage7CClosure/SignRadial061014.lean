import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis103
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns061009
import Stage7CClosure.SignColumns061010
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0084 : Job table061 :=
  ⟨Adaptive.basis0551, some columns061_039, values061% Adaptive.basis0551, 0, (0,0,1), 17080270185601523759513655, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0084 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0084 = true := by decide +kernel

def job061_0085 : Job table061 :=
  ⟨Adaptive.basis0552, some columns061_040, values061% Adaptive.basis0552, 0, (0,0,1), 43436954559902104643069542, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0085 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0085 = true := by decide +kernel

def job061_0086 : Job table061 :=
  ⟨Adaptive.basis0620, some columns061_041, values061% Adaptive.basis0620, 0, (0,0,1), 20923172773032345697961254, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0086 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0086 = true := by decide +kernel

def job061_0087 : Job table061 :=
  ⟨Adaptive.basis0621, some columns061_041, values061% Adaptive.basis0621, 0, (0,0,1), 10206842211569128685594214, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0087 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0087 = true := by decide +kernel

def job061_0088 : Job table061 :=
  ⟨radial0038, some columns061_042, values061% radial0038, 0, (0,0,1), 403797137695064755001335, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0088 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0088 = true := by decide +kernel

def job061_0089 : Job table061 :=
  ⟨Adaptive.basis0553, some columns061_043, values061% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0089 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0089 = true := by decide +kernel


end Stage7C.Sign
