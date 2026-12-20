import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns072000
import Stage7CClosure.SignWindows072000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job072_0006 : Job table072 :=
  ⟨Adaptive.basis0004, some columns072_000, values072% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice072_000_0, true)]⟩
theorem ok072_0006 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0006 = true := by decide +kernel

def job072_0007 : Job table072 :=
  ⟨Adaptive.basis0005, some columns072_000, values072% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice072_000_0, true)]⟩
theorem ok072_0007 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0007 = true := by decide +kernel

def job072_0008 : Job table072 :=
  ⟨Adaptive.basis0006, some columns072_000, values072% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice072_000_0, true)]⟩
theorem ok072_0008 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0008 = true := by decide +kernel

def job072_0009 : Job table072 :=
  ⟨Adaptive.basis0007, some columns072_000, values072% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice072_000_0, false)]⟩
theorem ok072_0009 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0009 = true := by decide +kernel

def job072_0010 : Job table072 :=
  ⟨Adaptive.basis0008, some columns072_000, values072% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice072_000_0, true)]⟩
theorem ok072_0010 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0010 = true := by decide +kernel

def job072_0011 : Job table072 :=
  ⟨radial0020, some columns072_000, values072% radial0020, 0, (0,0,1), 278234730067696389978105440498971, 929, [(slice072_000_0, true)]⟩
theorem ok072_0011 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0011 = true := by decide +kernel


end Stage7C.Sign
