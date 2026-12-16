import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0090 : Basis := ⟨464192, 469312, 656129, false,
  signBasis% 464192 469312 656129 0 0, signBasis% 464192 469312 656129 0 1, by decide +kernel⟩

def radial0091 : Basis := ⟨469312, 474432, 656129, false,
  signBasis% 469312 474432 656129 0 0, signBasis% 469312 474432 656129 0 1, by decide +kernel⟩

def radial0092 : Basis := ⟨474432, 479552, 721665, false,
  signBasis% 474432 479552 721665 0 0, signBasis% 474432 479552 721665 0 1, by decide +kernel⟩

def radial0093 : Basis := ⟨935232, 945472, 2563, true,
  signBasis% 935232 945472 2563 1 0, signBasis% 935232 945472 2563 1 1, by decide +kernel⟩

def radial0094 : Basis := ⟨945472, 955712, 2563, true,
  signBasis% 945472 955712 2563 1 0, signBasis% 945472 955712 2563 1 1, by decide +kernel⟩

def radial0095 : Basis := ⟨1160512, 1201472, 4100, false,
  signBasis% 1160512 1201472 4100 0 0, signBasis% 1160512 1201472 4100 0 1, by decide +kernel⟩


end Stage7C.Sign
