import Stage7CClosure.AdaptiveBasis007
import Stage7CClosure.AdaptiveBasis008
import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns061002
import Stage7CClosure.SignColumns061003
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0036 : Job table061 :=
  ⟨radial0026, some columns061_011, values061% radial0026, 0, (0,0,1), 23733947468962086433440104, 1931, [(slice061_000_0, false)]⟩
theorem ok061_0036 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0036 = true := by decide +kernel

def job061_0037 : Job table061 :=
  ⟨Adaptive.basis0144, some columns061_012, values061% Adaptive.basis0144, 0, (0,0,1), 617634887207707000060282, 1933, [(slice061_000_0, false)]⟩
theorem ok061_0037 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0037 = true := by decide +kernel

def job061_0038 : Job table061 :=
  ⟨Adaptive.basis0047, some columns061_013, values061% Adaptive.basis0047, 0, (0,0,1), 13958778021974795195074073, 1934, [(slice061_000_0, false)]⟩
theorem ok061_0038 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0038 = true := by decide +kernel

def job061_0039 : Job table061 :=
  ⟨Adaptive.basis0048, some columns061_014, values061% Adaptive.basis0048, 0, (0,0,1), 31523333235213497522629070, 1936, [(slice061_000_0, false)]⟩
theorem ok061_0039 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0039 = true := by decide +kernel

def job061_0040 : Job table061 :=
  ⟨Adaptive.basis0049, some columns061_014, values061% Adaptive.basis0049, 0, (0,0,1), 53599725858199975303731540, 1938, [(slice061_000_0, false)]⟩
theorem ok061_0040 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0040 = true := by decide +kernel

def job061_0041 : Job table061 :=
  ⟨Adaptive.basis0050, some columns061_015, values061% Adaptive.basis0050, 0, (0,0,1), 67588372990630240247923663, 1939, [(slice061_000_0, false)]⟩
theorem ok061_0041 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0041 = true := by decide +kernel


end Stage7C.Sign
