import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.SignColumns061000
import Stage7CClosure.SignColumns061012
import Stage7CClosure.SignColumns061013
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0096 : Job table061 :=
  ⟨Adaptive.basis0121, some columns061_048, values061% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0096 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0096 = true := by decide +kernel

def job061_0097 : Job table061 :=
  ⟨Adaptive.basis0486, some columns061_049, values061% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0097 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0097 = true := by decide +kernel

def job061_0098 : Job table061 :=
  ⟨Adaptive.basis0559, some columns061_050, values061% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0098 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0098 = true := by decide +kernel

def job061_0099 : Job table061 :=
  ⟨Adaptive.basis0342, some columns061_051, values061% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0099 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0099 = true := by decide +kernel

def job061_0100 : Job table061 :=
  ⟨Adaptive.basis0487, some columns061_052, values061% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0100 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0100 = true := by decide +kernel

def job061_0101 : Job table061 :=
  ⟨Adaptive.basis0561, some columns061_000, values061% Adaptive.basis0561, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice061_000_0, false)]⟩
theorem ok061_0101 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0101 = true := by decide +kernel


end Stage7C.Sign
