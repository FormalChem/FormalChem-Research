import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0102 : Basis := ⟨2839872, 3495232, 0, false,
  signBasis% 2839872 3495232 0 0 0, signBasis% 2839872 3495232 0 0 1, by decide +kernel⟩

def radial0103 : Basis := ⟨269632, 274752, 196864, true,
  signBasis% 269632 274752 196864 1 0, signBasis% 269632 274752 196864 1 1, by decide +kernel⟩

def radial0104 : Basis := ⟨274752, 279872, 262400, true,
  signBasis% 274752 279872 262400 1 0, signBasis% 274752 279872 262400 1 1, by decide +kernel⟩

def radial0105 : Basis := ⟨1201472, 1242432, 4356, false,
  signBasis% 1201472 1242432 4356 0 0, signBasis% 1201472 1242432 4356 0 1, by decide +kernel⟩

def radial0106 : Basis := ⟨1242432, 1283392, 4869, false,
  signBasis% 1242432 1283392 4869 0 0, signBasis% 1242432 1283392 4869 0 1, by decide +kernel⟩

def radial0107 : Basis := ⟨1283392, 1365312, 5125, false,
  signBasis% 1283392 1365312 5125 0 0, signBasis% 1283392 1365312 5125 0 1, by decide +kernel⟩


end Stage7C.Sign
