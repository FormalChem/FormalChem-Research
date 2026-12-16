import Stage7CClosure.AdaptiveBasis034
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis103
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns061011
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0090 : Job table061 :=
  ⟨Adaptive.basis0554, some columns061_044, values061% Adaptive.basis0554, 0, (0,0,1), 280580999949517647821599, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0090 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0090 = true := by decide +kernel

def job061_0091 : Job table061 :=
  ⟨Adaptive.basis0623, some columns061_044, values061% Adaptive.basis0623, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0091 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0091 = true := by decide +kernel

def job061_0092 : Job table061 :=
  ⟨Adaptive.basis0207, some columns061_045, values061% Adaptive.basis0207, 0, (0,0,1), 1339692866817315174700373, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0092 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0092 = true := by decide +kernel

def job061_0093 : Job table061 :=
  ⟨radial0039, some columns061_045, values061% radial0039, 0, (0,0,1), 622278995256822058557650, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0093 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0093 = true := by decide +kernel

def job061_0094 : Job table061 :=
  ⟨Adaptive.basis0624, some columns061_046, values061% Adaptive.basis0624, 0, (0,0,1), 1231382009823104732794045, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0094 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0094 = true := by decide +kernel

def job061_0095 : Job table061 :=
  ⟨Adaptive.basis0625, some columns061_047, values061% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0095 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0095 = true := by decide +kernel


end Stage7C.Sign
