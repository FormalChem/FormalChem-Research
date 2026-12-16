import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0048 : Basis := ⟨361792, 372032, 393728, true,
  signBasis% 361792 372032 393728 1 0, signBasis% 361792 372032 393728 1 1, by decide +kernel⟩

def radial0049 : Basis := ⟨372032, 382272, 459264, true,
  signBasis% 372032 382272 459264 1 0, signBasis% 372032 382272 459264 1 1, by decide +kernel⟩

def radial0050 : Basis := ⟨546112, 556352, 918529, true,
  signBasis% 546112 556352 918529 1 0, signBasis% 546112 556352 918529 1 1, by decide +kernel⟩

def radial0051 : Basis := ⟨556352, 566592, 984065, true,
  signBasis% 556352 566592 984065 1 0, signBasis% 556352 566592 984065 1 1, by decide +kernel⟩

def radial0052 : Basis := ⟨638272, 648512, 1246465, false,
  signBasis% 638272 648512 1246465 0 0, signBasis% 638272 648512 1246465 0 1, by decide +kernel⟩

def radial0053 : Basis := ⟨668992, 679232, 1281, false,
  signBasis% 668992 679232 1281 0 0, signBasis% 668992 679232 1281 0 1, by decide +kernel⟩


end Stage7C.Sign
