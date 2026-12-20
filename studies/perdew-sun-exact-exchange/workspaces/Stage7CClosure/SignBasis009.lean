import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0054 : Basis := ⟨679232, 689472, 1281, false,
  signBasis% 679232 689472 1281 0 0, signBasis% 679232 689472 1281 0 1, by decide +kernel⟩

def radial0055 : Basis := ⟨1365312, 1406272, 6, true,
  signBasis% 1365312 1406272 6 1 0, signBasis% 1365312 1406272 6 1 1, by decide +kernel⟩

def radial0056 : Basis := ⟨1406272, 1447232, 6, true,
  signBasis% 1406272 1447232 6 1 0, signBasis% 1406272 1447232 6 1 1, by decide +kernel⟩

def radial0057 : Basis := ⟨1447232, 1488192, 6, true,
  signBasis% 1447232 1488192 6 1 0, signBasis% 1447232 1488192 6 1 1, by decide +kernel⟩

def radial0058 : Basis := ⟨1488192, 1529152, 7, true,
  signBasis% 1488192 1529152 7 1 0, signBasis% 1488192 1529152 7 1 1, by decide +kernel⟩

def radial0059 : Basis := ⟨116032, 121152, 65536, true,
  signBasis% 116032 121152 65536 1 0, signBasis% 116032 121152 65536 1 1, by decide +kernel⟩


end Stage7C.Sign
