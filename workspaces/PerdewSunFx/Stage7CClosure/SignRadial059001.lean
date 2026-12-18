import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns059000
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0006 : Job table059 :=
  ⟨Adaptive.basis0004, some columns059_000, values059% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice059_000_0, true)]⟩
theorem ok059_0006 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0006 = true := by decide +kernel

def job059_0007 : Job table059 :=
  ⟨Adaptive.basis0005, some columns059_000, values059% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice059_000_0, true)]⟩
theorem ok059_0007 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0007 = true := by decide +kernel

def job059_0008 : Job table059 :=
  ⟨Adaptive.basis0006, some columns059_000, values059% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice059_000_0, true)]⟩
theorem ok059_0008 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0008 = true := by decide +kernel

def job059_0009 : Job table059 :=
  ⟨Adaptive.basis0007, some columns059_000, values059% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice059_000_0, true)]⟩
theorem ok059_0009 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0009 = true := by decide +kernel

def job059_0010 : Job table059 :=
  ⟨Adaptive.basis0008, some columns059_000, values059% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice059_000_0, true)]⟩
theorem ok059_0010 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0010 = true := by decide +kernel

def job059_0011 : Job table059 :=
  ⟨Adaptive.basis0009, some columns059_000, values059% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice059_000_0, true)]⟩
theorem ok059_0011 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0011 = true := by decide +kernel


end Stage7C.Sign
