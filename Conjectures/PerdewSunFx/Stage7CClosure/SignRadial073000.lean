import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns073000
import Stage7CClosure.SignWindows073000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job073_0000 : Job table073 :=
  ⟨Adaptive.basis0000, some columns073_000, values073% Adaptive.basis0000, 0, (0,0,1), 91475821491586967040940882914063, 126, [(slice073_000_0, false)]⟩
theorem ok073_0000 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0000 = true := by decide +kernel

def job073_0001 : Job table073 :=
  ⟨Adaptive.basis0001, some columns073_000, values073% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice073_000_0, false)]⟩
theorem ok073_0001 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0001 = true := by decide +kernel

def job073_0002 : Job table073 :=
  ⟨Adaptive.basis0223, some columns073_000, values073% Adaptive.basis0223, 0, (0,0,1), 91288934232694442418892388564390, 126, [(slice073_000_0, false)]⟩
theorem ok073_0002 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0002 = true := by decide +kernel

def job073_0003 : Job table073 :=
  ⟨Adaptive.basis0027, some columns073_000, values073% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice073_000_0, false)]⟩
theorem ok073_0003 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0003 = true := by decide +kernel

def job073_0004 : Job table073 :=
  ⟨Adaptive.basis0002, some columns073_000, values073% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice073_000_0, false)]⟩
theorem ok073_0004 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0004 = true := by decide +kernel

def job073_0005 : Job table073 :=
  ⟨Adaptive.basis0003, some columns073_000, values073% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice073_000_0, false)]⟩
theorem ok073_0005 : run table073 554834188262093042052887535851405312 658680125432789594623497462435807232 0 job073_0005 = true := by decide +kernel


end Stage7C.Sign
