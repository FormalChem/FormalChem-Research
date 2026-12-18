import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0222 : Basis := ⟨396352, 397632, 459264, false,
  signBasis% 396352 397632 459264 0 0, signBasis% 396352 397632 459264 0 1, by decide +kernel⟩

def radial0223 : Basis := ⟨412992, 418112, 524801, false,
  signBasis% 412992 418112 524801 0 0, signBasis% 412992 418112 524801 0 1, by decide +kernel⟩

def radial0224 : Basis := ⟨423232, 425792, 524801, false,
  signBasis% 423232 425792 524801 0 0, signBasis% 423232 425792 524801 0 1, by decide +kernel⟩

def radial0225 : Basis := ⟨425792, 428352, 524801, false,
  signBasis% 425792 428352 524801 0 0, signBasis% 425792 428352 524801 0 1, by decide +kernel⟩

def radial0226 : Basis := ⟨443712, 446272, 590337, false,
  signBasis% 443712 446272 590337 0 0, signBasis% 443712 446272 590337 0 1, by decide +kernel⟩

def radial0227 : Basis := ⟨446272, 448832, 590337, false,
  signBasis% 446272 448832 590337 0 0, signBasis% 446272 448832 590337 0 1, by decide +kernel⟩


end Stage7C.Sign
