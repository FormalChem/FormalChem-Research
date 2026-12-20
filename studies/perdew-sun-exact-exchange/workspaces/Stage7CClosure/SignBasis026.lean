import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0156 : Basis := ⟨428352, 430912, 590337, false,
  signBasis% 428352 430912 590337 0 0, signBasis% 428352 430912 590337 0 1, by decide +kernel⟩

def radial0157 : Basis := ⟨430912, 433472, 590337, false,
  signBasis% 430912 433472 590337 0 0, signBasis% 430912 433472 590337 0 1, by decide +kernel⟩

def radial0158 : Basis := ⟨433472, 436032, 590337, false,
  signBasis% 433472 436032 590337 0 0, signBasis% 433472 436032 590337 0 1, by decide +kernel⟩

def radial0159 : Basis := ⟨436032, 438592, 590337, false,
  signBasis% 436032 438592 590337 0 0, signBasis% 436032 438592 590337 0 1, by decide +kernel⟩

def radial0160 : Basis := ⟨525632, 530752, 852737, true,
  signBasis% 525632 530752 852737 1 0, signBasis% 525632 530752 852737 1 1, by decide +kernel⟩

def radial0161 : Basis := ⟨530752, 535872, 852737, true,
  signBasis% 530752 535872 852737 1 0, signBasis% 530752 535872 852737 1 1, by decide +kernel⟩


end Stage7C.Sign
