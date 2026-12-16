import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0150 : Basis := ⟨366912, 372032, 393728, true,
  signBasis% 366912 372032 393728 1 0, signBasis% 366912 372032 393728 1 1, by decide +kernel⟩

def radial0151 : Basis := ⟨387392, 389952, 459264, true,
  signBasis% 387392 389952 459264 1 0, signBasis% 387392 389952 459264 1 1, by decide +kernel⟩

def radial0152 : Basis := ⟨389952, 392512, 459264, true,
  signBasis% 389952 392512 459264 1 0, signBasis% 389952 392512 459264 1 1, by decide +kernel⟩

def radial0153 : Basis := ⟨412992, 415552, 524800, false,
  signBasis% 412992 415552 524800 0 0, signBasis% 412992 415552 524800 0 1, by decide +kernel⟩

def radial0154 : Basis := ⟨418112, 423232, 524801, false,
  signBasis% 418112 423232 524801 0 0, signBasis% 418112 423232 524801 0 1, by decide +kernel⟩

def radial0155 : Basis := ⟨423232, 428352, 524801, false,
  signBasis% 423232 428352 524801 0 0, signBasis% 423232 428352 524801 0 1, by decide +kernel⟩


end Stage7C.Sign
