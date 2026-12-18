import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0246 : Basis := ⟨730432, 735552, 1538, false,
  signBasis% 730432 735552 1538 0 0, signBasis% 730432 735552 1538 0 1, by decide +kernel⟩

def radial0247 : Basis := ⟨735552, 740672, 1538, false,
  signBasis% 735552 740672 1538 0 0, signBasis% 735552 740672 1538 0 1, by decide +kernel⟩

def radial0248 : Basis := ⟨750912, 756032, 1794, false,
  signBasis% 750912 756032 1794 0 0, signBasis% 750912 756032 1794 0 1, by decide +kernel⟩

def radial0249 : Basis := ⟨756032, 761152, 1794, false,
  signBasis% 756032 761152 1794 0 0, signBasis% 756032 761152 1794 0 1, by decide +kernel⟩

def radial0250 : Basis := ⟨761152, 766272, 1794, false,
  signBasis% 761152 766272 1794 0 0, signBasis% 761152 766272 1794 0 1, by decide +kernel⟩

def radial0251 : Basis := ⟨924992, 935232, 2563, false,
  signBasis% 924992 935232 2563 0 0, signBasis% 924992 935232 2563 0 1, by decide +kernel⟩


end Stage7C.Sign
