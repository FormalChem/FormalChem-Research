import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0180 : Basis := ⟨1058112, 1078592, 3331, false,
  signBasis% 1058112 1078592 3331 0 0, signBasis% 1058112 1078592 3331 0 1, by decide +kernel⟩

def radial0181 : Basis := ⟨1078592, 1099072, 3587, false,
  signBasis% 1078592 1099072 3587 0 0, signBasis% 1078592 1099072 3587 0 1, by decide +kernel⟩

def radial0182 : Basis := ⟨1099072, 1119552, 3588, false,
  signBasis% 1099072 1119552 3588 0 0, signBasis% 1099072 1119552 3588 0 1, by decide +kernel⟩

def radial0183 : Basis := ⟨1201472, 1283392, 4612, false,
  signBasis% 1201472 1283392 4612 0 0, signBasis% 1201472 1283392 4612 0 1, by decide +kernel⟩

def radial0184 : Basis := ⟨156992, 162112, 65536, true,
  signBasis% 156992 162112 65536 1 0, signBasis% 156992 162112 65536 1 1, by decide +kernel⟩

def radial0185 : Basis := ⟨162112, 167232, 65536, true,
  signBasis% 162112 167232 65536 1 0, signBasis% 162112 167232 65536 1 1, by decide +kernel⟩


end Stage7C.Sign
