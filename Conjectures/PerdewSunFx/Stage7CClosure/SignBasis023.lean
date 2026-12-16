import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0138 : Basis := ⟨1365312, 1447232, 6, false,
  signBasis% 1365312 1447232 6 0 0, signBasis% 1365312 1447232 6 0 1, by decide +kernel⟩

def radial0139 : Basis := ⟨116032, 118592, 65536, true,
  signBasis% 116032 118592 65536 1 0, signBasis% 116032 118592 65536 1 1, by decide +kernel⟩

def radial0140 : Basis := ⟨118592, 121152, 65536, true,
  signBasis% 118592 121152 65536 1 0, signBasis% 118592 121152 65536 1 1, by decide +kernel⟩

def radial0141 : Basis := ⟨269632, 272192, 196864, true,
  signBasis% 269632 272192 196864 1 0, signBasis% 269632 272192 196864 1 1, by decide +kernel⟩

def radial0142 : Basis := ⟨272192, 274752, 196864, true,
  signBasis% 272192 274752 196864 1 0, signBasis% 272192 274752 196864 1 1, by decide +kernel⟩

def radial0143 : Basis := ⟨274752, 277312, 262400, true,
  signBasis% 274752 277312 262400 1 0, signBasis% 274752 277312 262400 1 1, by decide +kernel⟩


end Stage7C.Sign
