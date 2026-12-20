import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns058000
import Stage7CClosure.SignWindows058000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job058_0006 : Job table058 :=
  ⟨Adaptive.basis0004, some columns058_000, values058% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice058_000_0, false)]⟩
theorem ok058_0006 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0006 = true := by decide +kernel

def job058_0007 : Job table058 :=
  ⟨Adaptive.basis0005, some columns058_000, values058% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice058_000_0, false)]⟩
theorem ok058_0007 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0007 = true := by decide +kernel

def job058_0008 : Job table058 :=
  ⟨Adaptive.basis0006, some columns058_000, values058% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice058_000_0, false)]⟩
theorem ok058_0008 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0008 = true := by decide +kernel

def job058_0009 : Job table058 :=
  ⟨Adaptive.basis0007, some columns058_000, values058% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice058_000_0, false)]⟩
theorem ok058_0009 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0009 = true := by decide +kernel

def job058_0010 : Job table058 :=
  ⟨Adaptive.basis0008, some columns058_000, values058% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice058_000_0, true)]⟩
theorem ok058_0010 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0010 = true := by decide +kernel

def job058_0011 : Job table058 :=
  ⟨Adaptive.basis0009, some columns058_000, values058% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice058_000_0, true)]⟩
theorem ok058_0011 : run table058 33008353979342865385572654764785664 39498725052511399921235775176310784 0 job058_0011 = true := by decide +kernel


end Stage7C.Sign
