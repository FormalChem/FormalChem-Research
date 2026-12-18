import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns061000
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0102 : Job table061 :=
  ⟨Adaptive.basis0626, some columns061_000, values061% Adaptive.basis0626, 0, (0,0,1), 1334035865301377578871466, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0102 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0102 = true := by decide +kernel

def job061_0103 : Job table061 :=
  ⟨Adaptive.basis0627, some columns061_000, values061% Adaptive.basis0627, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0103 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0103 = true := by decide +kernel

def job061_0104 : Job table061 :=
  ⟨Adaptive.basis0220, some columns061_000, values061% Adaptive.basis0220, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice061_000_0, false)]⟩
theorem ok061_0104 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0104 = true := by decide +kernel

def job061_0105 : Job table061 :=
  ⟨Adaptive.basis0128, some columns061_000, values061% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice061_000_0, false)]⟩
theorem ok061_0105 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0105 = true := by decide +kernel

def job061_0106 : Job table061 :=
  ⟨Adaptive.basis0129, some columns061_000, values061% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice061_000_0, false)]⟩
theorem ok061_0106 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0106 = true := by decide +kernel

def job061_0107 : Job table061 :=
  ⟨Adaptive.basis0344, some columns061_000, values061% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice061_000_0, false)]⟩
theorem ok061_0107 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0107 = true := by decide +kernel


end Stage7C.Sign
