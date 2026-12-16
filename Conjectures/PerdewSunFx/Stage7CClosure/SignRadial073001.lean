import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns073000
import Stage7CClosure.SignWindows073000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job073_0006 : Job table073 :=
  ⟨Adaptive.basis0004, some columns073_000, values073% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice073_000_0, false)]⟩
theorem ok073_0006 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0006 = true := by decide +kernel

def job073_0007 : Job table073 :=
  ⟨Adaptive.basis0005, some columns073_000, values073% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice073_000_0, false)]⟩
theorem ok073_0007 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0007 = true := by decide +kernel

def job073_0008 : Job table073 :=
  ⟨Adaptive.basis0006, some columns073_000, values073% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice073_000_0, false)]⟩
theorem ok073_0008 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0008 = true := by decide +kernel

def job073_0009 : Job table073 :=
  ⟨Adaptive.basis0007, some columns073_000, values073% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice073_000_0, false)]⟩
theorem ok073_0009 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0009 = true := by decide +kernel

def job073_0010 : Job table073 :=
  ⟨Adaptive.basis0008, some columns073_000, values073% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice073_000_0, true)]⟩
theorem ok073_0010 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0010 = true := by decide +kernel

def job073_0011 : Job table073 :=
  ⟨radial0020, some columns073_000, values073% radial0020, 0, (0,0,1), 276022157640671500770254979748812, 929, [(slice073_000_0, true)]⟩
theorem ok073_0011 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0011 = true := by decide +kernel


end Stage7C.Sign
