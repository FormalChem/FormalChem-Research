import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0108 : Basis := ⟨1406272, 1447232, 6, false,
  signBasis% 1406272 1447232 6 0 0, signBasis% 1406272 1447232 6 0 1, by decide +kernel⟩

def radial0109 : Basis := ⟨2184512, 2348352, 15, false,
  signBasis% 2184512 2348352 15 0 0, signBasis% 2184512 2348352 15 0 1, by decide +kernel⟩

def radial0110 : Basis := ⟨259392, 264512, 196864, true,
  signBasis% 259392 264512 196864 1 0, signBasis% 259392 264512 196864 1 1, by decide +kernel⟩

def radial0111 : Basis := ⟨264512, 269632, 196864, true,
  signBasis% 264512 269632 196864 1 0, signBasis% 264512 269632 196864 1 1, by decide +kernel⟩

def radial0112 : Basis := ⟨279872, 284992, 262400, true,
  signBasis% 279872 284992 262400 1 0, signBasis% 279872 284992 262400 1 1, by decide +kernel⟩

def radial0113 : Basis := ⟨284992, 290112, 262400, true,
  signBasis% 284992 290112 262400 1 0, signBasis% 284992 290112 262400 1 1, by decide +kernel⟩


end Stage7C.Sign
