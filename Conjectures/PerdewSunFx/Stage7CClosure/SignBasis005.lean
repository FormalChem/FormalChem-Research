import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0030 : Basis := ⟨617792, 628032, 1180929, true,
  signBasis% 617792 628032 1180929 1 0, signBasis% 617792 628032 1180929 1 1, by decide +kernel⟩

def radial0031 : Basis := ⟨709952, 720192, 1537, true,
  signBasis% 709952 720192 1537 1 0, signBasis% 709952 720192 1537 1 1, by decide +kernel⟩

def radial0032 : Basis := ⟨720192, 730432, 1538, true,
  signBasis% 720192 730432 1538 1 0, signBasis% 720192 730432 1538 1 1, by decide +kernel⟩

def radial0033 : Basis := ⟨730432, 740672, 1538, true,
  signBasis% 730432 740672 1538 1 0, signBasis% 730432 740672 1538 1 1, by decide +kernel⟩

def radial0034 : Basis := ⟨740672, 750912, 1538, true,
  signBasis% 740672 750912 1538 1 0, signBasis% 740672 750912 1538 1 1, by decide +kernel⟩

def radial0035 : Basis := ⟨750912, 761152, 1794, true,
  signBasis% 750912 761152 1794 1 0, signBasis% 750912 761152 1794 1 1, by decide +kernel⟩


end Stage7C.Sign
