import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0216 : Basis := ⟨391232, 391872, 459264, true,
  signBasis% 391232 391872 459264 1 0, signBasis% 391232 391872 459264 1 1, by decide +kernel⟩

def radial0217 : Basis := ⟨391872, 392512, 459264, true,
  signBasis% 391872 392512 459264 1 0, signBasis% 391872 392512 459264 1 1, by decide +kernel⟩

def radial0218 : Basis := ⟨392512, 393152, 459264, true,
  signBasis% 392512 393152 459264 1 0, signBasis% 392512 393152 459264 1 1, by decide +kernel⟩

def radial0219 : Basis := ⟨393152, 393792, 459264, true,
  signBasis% 393152 393792 459264 1 0, signBasis% 393152 393792 459264 1 1, by decide +kernel⟩

def radial0220 : Basis := ⟨393792, 395072, 459264, false,
  signBasis% 393792 395072 459264 0 0, signBasis% 393792 395072 459264 0 1, by decide +kernel⟩

def radial0221 : Basis := ⟨395072, 396352, 459264, false,
  signBasis% 395072 396352 459264 0 0, signBasis% 395072 396352 459264 0 1, by decide +kernel⟩


end Stage7C.Sign
