import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0114 : Basis := ⟨290112, 295232, 262400, true,
  signBasis% 290112 295232 262400 1 0, signBasis% 290112 295232 262400 1 1, by decide +kernel⟩

def radial0115 : Basis := ⟨295232, 300352, 262400, true,
  signBasis% 295232 300352 262400 1 0, signBasis% 295232 300352 262400 1 1, by decide +kernel⟩

def radial0116 : Basis := ⟨479552, 484672, 721665, false,
  signBasis% 479552 484672 721665 0 0, signBasis% 479552 484672 721665 0 1, by decide +kernel⟩

def radial0117 : Basis := ⟨484672, 489792, 721665, false,
  signBasis% 484672 489792 721665 0 0, signBasis% 484672 489792 721665 0 1, by decide +kernel⟩

def radial0118 : Basis := ⟨935232, 955712, 2563, false,
  signBasis% 935232 955712 2563 0 0, signBasis% 935232 955712 2563 0 1, by decide +kernel⟩

def radial0119 : Basis := ⟨955712, 976192, 2819, false,
  signBasis% 955712 976192 2819 0 0, signBasis% 955712 976192 2819 0 1, by decide +kernel⟩


end Stage7C.Sign
