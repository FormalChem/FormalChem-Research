import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0270 : Basis := ⟨64832, 67392, 0, true,
  signBasis% 64832 67392 0 1 0, signBasis% 64832 67392 0 1 1, by decide +kernel⟩

def radial0271 : Basis := ⟨67392, 69952, 0, false,
  signBasis% 67392 69952 0 0 0, signBasis% 67392 69952 0 0 1, by decide +kernel⟩

def radial0272 : Basis := ⟨69952, 72512, 0, false,
  signBasis% 69952 72512 0 0 0, signBasis% 69952 72512 0 0 1, by decide +kernel⟩

def radial0273 : Basis := ⟨72512, 75072, 0, true,
  signBasis% 72512 75072 0 1 0, signBasis% 72512 75072 0 1 1, by decide +kernel⟩

def radial0274 : Basis := ⟨95552, 98112, 0, false,
  signBasis% 95552 98112 0 0 0, signBasis% 95552 98112 0 0 1, by decide +kernel⟩

def radial0275 : Basis := ⟨98112, 100672, 0, true,
  signBasis% 98112 100672 0 1 0, signBasis% 98112 100672 0 1 1, by decide +kernel⟩


end Stage7C.Sign
