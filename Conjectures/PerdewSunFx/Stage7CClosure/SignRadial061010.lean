import Stage7CClosure.AdaptiveBasis010
import Stage7CClosure.SignBasis005
import Stage7CClosure.SignColumns061006
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0060 : Job table061 :=
  ⟨Adaptive.basis0064, some columns061_026, values061% Adaptive.basis0064, 0, (0,0,1), 50066179496278724778720057, 1965, [(slice061_000_0, false)]⟩
theorem ok061_0060 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0060 = true := by decide +kernel

def job061_0061 : Job table061 :=
  ⟨Adaptive.basis0065, some columns061_026, values061% Adaptive.basis0065, 0, (0,0,1), 64828616812217054791772635, 1966, [(slice061_000_0, false)]⟩
theorem ok061_0061 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0061 = true := by decide +kernel

def job061_0062 : Job table061 :=
  ⟨radial0031, some columns061_026, values061% radial0031, 0, (0,0,1), 73539450839854949616178585, 1967, [(slice061_000_0, false)]⟩
theorem ok061_0062 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0062 = true := by decide +kernel

def job061_0063 : Job table061 :=
  ⟨radial0032, some columns061_027, values061% radial0032, 0, (0,0,1), 95391580165300028159644425, 1969, [(slice061_000_0, false)]⟩
theorem ok061_0063 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0063 = true := by decide +kernel

def job061_0064 : Job table061 :=
  ⟨radial0033, some columns061_027, values061% radial0033, 0, (0,0,1), 96645480341215610798372755, 1970, [(slice061_000_0, false)]⟩
theorem ok061_0064 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0064 = true := by decide +kernel

def job061_0065 : Job table061 :=
  ⟨radial0034, some columns061_027, values061% radial0034, 0, (0,0,1), 97731754138154213416425817, 1971, [(slice061_000_0, false)]⟩
theorem ok061_0065 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0065 = true := by decide +kernel


end Stage7C.Sign
