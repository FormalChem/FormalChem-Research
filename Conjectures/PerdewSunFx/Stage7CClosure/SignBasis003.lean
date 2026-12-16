import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0018 : Basis := ⟨1938752, 2020672, 11, true,
  signBasis% 1938752 2020672 11 1 0, signBasis% 1938752 2020672 11 1 1, by decide +kernel⟩

def radial0019 : Basis := ⟨2430272, 2512192, 18, false,
  signBasis% 2430272 2512192 18 0 0, signBasis% 2430272 2512192 18 0 1, by decide +kernel⟩

def radial0020 : Basis := ⟨28992, 34112, 0, true,
  signBasis% 28992 34112 0 1 0, signBasis% 28992 34112 0 1 1, by decide +kernel⟩

def radial0021 : Basis := ⟨259392, 269632, 196864, true,
  signBasis% 259392 269632 196864 1 0, signBasis% 259392 269632 196864 1 1, by decide +kernel⟩

def radial0022 : Basis := ⟨269632, 279872, 196864, true,
  signBasis% 269632 279872 196864 1 0, signBasis% 269632 279872 196864 1 1, by decide +kernel⟩

def radial0023 : Basis := ⟨300352, 320832, 262400, true,
  signBasis% 300352 320832 262400 1 0, signBasis% 300352 320832 262400 1 1, by decide +kernel⟩


end Stage7C.Sign
