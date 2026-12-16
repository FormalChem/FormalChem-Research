import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0252 : Basis := ⟨1692992, 1856832, 9, false,
  signBasis% 1692992 1856832 9 0 0, signBasis% 1692992 1856832 9 0 1, by decide +kernel⟩

def radial0253 : Basis := ⟨64832, 69952, 0, true,
  signBasis% 64832 69952 0 1 0, signBasis% 64832 69952 0 1 1, by decide +kernel⟩

def radial0254 : Basis := ⟨69952, 75072, 0, true,
  signBasis% 69952 75072 0 1 0, signBasis% 69952 75072 0 1 1, by decide +kernel⟩

def radial0255 : Basis := ⟨75072, 80192, 0, true,
  signBasis% 75072 80192 0 1 0, signBasis% 75072 80192 0 1 1, by decide +kernel⟩

def radial0256 : Basis := ⟨80192, 85312, 0, true,
  signBasis% 80192 85312 0 1 0, signBasis% 80192 85312 0 1 1, by decide +kernel⟩

def radial0257 : Basis := ⟨85312, 90432, 0, false,
  signBasis% 85312 90432 0 0 0, signBasis% 85312 90432 0 0 1, by decide +kernel⟩


end Stage7C.Sign
