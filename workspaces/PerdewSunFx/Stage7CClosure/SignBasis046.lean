import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0276 : Basis := ⟨105792, 108352, 65536, true,
  signBasis% 105792 108352 65536 1 0, signBasis% 105792 108352 65536 1 1, by decide +kernel⟩

def radial0277 : Basis := ⟨108352, 110912, 65536, true,
  signBasis% 108352 110912 65536 1 0, signBasis% 108352 110912 65536 1 1, by decide +kernel⟩

def radial0278 : Basis := ⟨39232, 40512, 0, true,
  signBasis% 39232 40512 0 1 0, signBasis% 39232 40512 0 1 1, by decide +kernel⟩

def radial0279 : Basis := ⟨40512, 41792, 0, true,
  signBasis% 40512 41792 0 1 0, signBasis% 40512 41792 0 1 1, by decide +kernel⟩

def radial0280 : Basis := ⟨28992, 31552, 0, true,
  signBasis% 28992 31552 0 1 0, signBasis% 28992 31552 0 1 1, by decide +kernel⟩

def radial0281 : Basis := ⟨31552, 34112, 0, true,
  signBasis% 31552 34112 0 1 0, signBasis% 31552 34112 0 1 1, by decide +kernel⟩


end Stage7C.Sign
