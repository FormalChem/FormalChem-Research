import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0066 : Basis := ⟨351552, 361792, 393472, true,
  signBasis% 351552 361792 393472 1 0, signBasis% 351552 361792 393472 1 1, by decide +kernel⟩

def radial0067 : Basis := ⟨382272, 387392, 459264, true,
  signBasis% 382272 387392 459264 1 0, signBasis% 382272 387392 459264 1 1, by decide +kernel⟩

def radial0068 : Basis := ⟨387392, 392512, 459264, true,
  signBasis% 387392 392512 459264 1 0, signBasis% 387392 392512 459264 1 1, by decide +kernel⟩

def radial0069 : Basis := ⟨397632, 400192, 459264, false,
  signBasis% 397632 400192 459264 0 0, signBasis% 397632 400192 459264 0 1, by decide +kernel⟩

def radial0070 : Basis := ⟨400192, 402752, 459264, false,
  signBasis% 400192 402752 459264 0 0, signBasis% 400192 402752 459264 0 1, by decide +kernel⟩

def radial0071 : Basis := ⟨1037632, 1058112, 3331, true,
  signBasis% 1037632 1058112 3331 1 0, signBasis% 1037632 1058112 3331 1 1, by decide +kernel⟩


end Stage7C.Sign
