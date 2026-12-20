import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0084 : Basis := ⟨392512, 395072, 459264, true,
  signBasis% 392512 395072 459264 1 0, signBasis% 392512 395072 459264 1 1, by decide +kernel⟩

def radial0085 : Basis := ⟨395072, 397632, 459264, false,
  signBasis% 395072 397632 459264 0 0, signBasis% 395072 397632 459264 0 1, by decide +kernel⟩

def radial0086 : Basis := ⟨438592, 443712, 590337, false,
  signBasis% 438592 443712 590337 0 0, signBasis% 438592 443712 590337 0 1, by decide +kernel⟩

def radial0087 : Basis := ⟨443712, 448832, 590337, false,
  signBasis% 443712 448832 590337 0 0, signBasis% 443712 448832 590337 0 1, by decide +kernel⟩

def radial0088 : Basis := ⟨448832, 453952, 590337, false,
  signBasis% 448832 453952 590337 0 0, signBasis% 448832 453952 590337 0 1, by decide +kernel⟩

def radial0089 : Basis := ⟨453952, 459072, 655873, false,
  signBasis% 453952 459072 655873 0 0, signBasis% 453952 459072 655873 0 1, by decide +kernel⟩


end Stage7C.Sign
