import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0210 : Basis := ⟨384832, 386112, 459264, true,
  signBasis% 384832 386112 459264 1 0, signBasis% 384832 386112 459264 1 1, by decide +kernel⟩

def radial0211 : Basis := ⟨386112, 387392, 459264, true,
  signBasis% 386112 387392 459264 1 0, signBasis% 386112 387392 459264 1 1, by decide +kernel⟩

def radial0212 : Basis := ⟨387392, 388672, 459264, true,
  signBasis% 387392 388672 459264 1 0, signBasis% 387392 388672 459264 1 1, by decide +kernel⟩

def radial0213 : Basis := ⟨388672, 389952, 459264, true,
  signBasis% 388672 389952 459264 1 0, signBasis% 388672 389952 459264 1 1, by decide +kernel⟩

def radial0214 : Basis := ⟨389952, 390592, 459264, true,
  signBasis% 389952 390592 459264 1 0, signBasis% 389952 390592 459264 1 1, by decide +kernel⟩

def radial0215 : Basis := ⟨390592, 391232, 459264, true,
  signBasis% 390592 391232 459264 1 0, signBasis% 390592 391232 459264 1 1, by decide +kernel⟩


end Stage7C.Sign
