import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns074000
import Stage7CClosure.SignWindows074000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job074_0000 : Job table074 :=
  ⟨Adaptive.basis0000, some columns074_000, values074% Adaptive.basis0000, 0, (0,0,1), 91473155516941763896725296227202, 126, [(slice074_000_0, false)]⟩
theorem ok074_0000 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0000 = true := by decide +kernel

def job074_0001 : Job table074 :=
  ⟨Adaptive.basis0001, some columns074_000, values074% Adaptive.basis0001, 0, (0,0,1), 91429826637644485349487749574142, 126, [(slice074_000_0, false)]⟩
theorem ok074_0001 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0001 = true := by decide +kernel

def job074_0002 : Job table074 :=
  ⟨Adaptive.basis0223, some columns074_000, values074% Adaptive.basis0223, 0, (0,0,1), 91190594078469697011115848142875, 126, [(slice074_000_0, false)]⟩
theorem ok074_0002 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0002 = true := by decide +kernel

def job074_0003 : Job table074 :=
  ⟨Adaptive.basis0027, some columns074_000, values074% Adaptive.basis0027, 0, (0,0,1), 91196214648178047714356792595722, 129, [(slice074_000_0, false)]⟩
theorem ok074_0003 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0003 = true := by decide +kernel

def job074_0004 : Job table074 :=
  ⟨Adaptive.basis0002, some columns074_000, values074% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice074_000_0, false)]⟩
theorem ok074_0004 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0004 = true := by decide +kernel

def job074_0005 : Job table074 :=
  ⟨Adaptive.basis0003, some columns074_000, values074% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice074_000_0, false)]⟩
theorem ok074_0005 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0005 = true := by decide +kernel


end Stage7C.Sign
