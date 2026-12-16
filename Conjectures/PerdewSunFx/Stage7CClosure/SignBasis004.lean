import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0024 : Basis := ⟨320832, 341312, 327936, true,
  signBasis% 320832 341312 327936 1 0, signBasis% 320832 341312 327936 1 1, by decide +kernel⟩

def radial0025 : Basis := ⟨418112, 423232, 524801, true,
  signBasis% 418112 423232 524801 1 0, signBasis% 418112 423232 524801 1 1, by decide +kernel⟩

def radial0026 : Basis := ⟨443712, 453952, 590337, false,
  signBasis% 443712 453952 590337 0 0, signBasis% 443712 453952 590337 0 1, by decide +kernel⟩

def radial0027 : Basis := ⟨566592, 576832, 984065, false,
  signBasis% 566592 576832 984065 0 0, signBasis% 566592 576832 984065 0 1, by decide +kernel⟩

def radial0028 : Basis := ⟨576832, 587072, 1049601, true,
  signBasis% 576832 587072 1049601 1 0, signBasis% 576832 587072 1049601 1 1, by decide +kernel⟩

def radial0029 : Basis := ⟨597312, 607552, 1115137, true,
  signBasis% 597312 607552 1115137 1 0, signBasis% 597312 607552 1115137 1 1, by decide +kernel⟩


end Stage7C.Sign
