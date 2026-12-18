import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns071000
import Stage7CClosure.SignWindows071000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job071_0006 : Job table071 :=
  ⟨Adaptive.basis0004, some columns071_000, values071% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice071_000_0, false)]⟩
theorem ok071_0006 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0006 = true := by decide +kernel

def job071_0007 : Job table071 :=
  ⟨Adaptive.basis0005, some columns071_000, values071% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice071_000_0, false)]⟩
theorem ok071_0007 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0007 = true := by decide +kernel

def job071_0008 : Job table071 :=
  ⟨Adaptive.basis0006, some columns071_000, values071% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice071_000_0, true)]⟩
theorem ok071_0008 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0008 = true := by decide +kernel

def job071_0009 : Job table071 :=
  ⟨Adaptive.basis0007, some columns071_000, values071% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice071_000_0, false)]⟩
theorem ok071_0009 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0009 = true := by decide +kernel

def job071_0010 : Job table071 :=
  ⟨Adaptive.basis0008, some columns071_000, values071% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice071_000_0, true)]⟩
theorem ok071_0010 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0010 = true := by decide +kernel

def job071_0011 : Job table071 :=
  ⟨radial0020, some columns071_000, values071% radial0020, 0, (0,0,1), 363953321130212694962282245289633, 929, [(slice071_000_0, true)]⟩
theorem ok071_0011 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0011 = true := by decide +kernel


end Stage7C.Sign
