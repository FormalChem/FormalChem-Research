import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0204 : Basis := ⟨372032, 374592, 393728, true,
  signBasis% 372032 374592 393728 1 0, signBasis% 372032 374592 393728 1 1, by decide +kernel⟩

def radial0205 : Basis := ⟨374592, 377152, 459264, true,
  signBasis% 374592 377152 459264 1 0, signBasis% 374592 377152 459264 1 1, by decide +kernel⟩

def radial0206 : Basis := ⟨377152, 379712, 459264, true,
  signBasis% 377152 379712 459264 1 0, signBasis% 377152 379712 459264 1 1, by decide +kernel⟩

def radial0207 : Basis := ⟨379712, 382272, 459264, true,
  signBasis% 379712 382272 459264 1 0, signBasis% 379712 382272 459264 1 1, by decide +kernel⟩

def radial0208 : Basis := ⟨382272, 383552, 459264, true,
  signBasis% 382272 383552 459264 1 0, signBasis% 382272 383552 459264 1 1, by decide +kernel⟩

def radial0209 : Basis := ⟨383552, 384832, 459264, true,
  signBasis% 383552 384832 459264 1 0, signBasis% 383552 384832 459264 1 1, by decide +kernel⟩


end Stage7C.Sign
