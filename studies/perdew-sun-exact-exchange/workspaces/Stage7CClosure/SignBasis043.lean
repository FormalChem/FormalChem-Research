import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0258 : Basis := ⟨90432, 95552, 0, false,
  signBasis% 90432 95552 0 0 0, signBasis% 90432 95552 0 0 1, by decide +kernel⟩

def radial0259 : Basis := ⟨100672, 105792, 0, true,
  signBasis% 100672 105792 0 1 0, signBasis% 100672 105792 0 1 1, by decide +kernel⟩

def radial0260 : Basis := ⟨105792, 110912, 65536, true,
  signBasis% 105792 110912 65536 1 0, signBasis% 105792 110912 65536 1 1, by decide +kernel⟩

def radial0261 : Basis := ⟨110912, 116032, 65536, true,
  signBasis% 110912 116032 65536 1 0, signBasis% 110912 116032 65536 1 1, by decide +kernel⟩

def radial0262 : Basis := ⟨136512, 141632, 65536, true,
  signBasis% 136512 141632 65536 1 0, signBasis% 136512 141632 65536 1 1, by decide +kernel⟩

def radial0263 : Basis := ⟨141632, 146752, 65536, true,
  signBasis% 141632 146752 65536 1 0, signBasis% 141632 146752 65536 1 1, by decide +kernel⟩


end Stage7C.Sign
