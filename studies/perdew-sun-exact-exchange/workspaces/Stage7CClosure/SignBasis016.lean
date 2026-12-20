import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0096 : Basis := ⟨1283392, 1324352, 5125, true,
  signBasis% 1283392 1324352 5125 1 0, signBasis% 1283392 1324352 5125 1 1, by decide +kernel⟩

def radial0097 : Basis := ⟨1324352, 1344832, 5, true,
  signBasis% 1324352 1344832 5 1 0, signBasis% 1324352 1344832 5 1 1, by decide +kernel⟩

def radial0098 : Basis := ⟨1344832, 1365312, 5, true,
  signBasis% 1344832 1365312 5 1 0, signBasis% 1344832 1365312 5 1 1, by decide +kernel⟩

def radial0099 : Basis := ⟨1365312, 1406272, 6, false,
  signBasis% 1365312 1406272 6 0 0, signBasis% 1365312 1406272 6 0 1, by decide +kernel⟩

def radial0100 : Basis := ⟨1447232, 1529152, 6, false,
  signBasis% 1447232 1529152 6 0 0, signBasis% 1447232 1529152 6 0 1, by decide +kernel⟩

def radial0101 : Basis := ⟨2676032, 2839872, 0, false,
  signBasis% 2676032 2839872 0 0 0, signBasis% 2676032 2839872 0 0 1, by decide +kernel⟩


end Stage7C.Sign
