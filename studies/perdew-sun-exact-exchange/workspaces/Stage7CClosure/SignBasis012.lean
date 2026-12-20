import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0072 : Basis := ⟨1058112, 1078592, 3331, true,
  signBasis% 1058112 1078592 3331 1 0, signBasis% 1058112 1078592 3331 1 1, by decide +kernel⟩

def radial0073 : Basis := ⟨1078592, 1099072, 3587, true,
  signBasis% 1078592 1099072 3587 1 0, signBasis% 1078592 1099072 3587 1 1, by decide +kernel⟩

def radial0074 : Basis := ⟨1099072, 1119552, 3588, true,
  signBasis% 1099072 1119552 3588 1 0, signBasis% 1099072 1119552 3588 1 1, by decide +kernel⟩

def radial0075 : Basis := ⟨1488192, 1529152, 7, false,
  signBasis% 1488192 1529152 7 0 0, signBasis% 1488192 1529152 7 0 1, by decide +kernel⟩

def radial0076 : Basis := ⟨1774912, 1856832, 10, false,
  signBasis% 1774912 1856832 10 0 0, signBasis% 1774912 1856832 10 0 1, by decide +kernel⟩

def radial0077 : Basis := ⟨249152, 251712, 196864, true,
  signBasis% 249152 251712 196864 1 0, signBasis% 249152 251712 196864 1 1, by decide +kernel⟩


end Stage7C.Sign
