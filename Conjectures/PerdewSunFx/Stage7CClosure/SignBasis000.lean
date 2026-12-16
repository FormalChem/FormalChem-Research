import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0000 : Basis := ⟨121152, 126272, 65536, true,
  signBasis% 121152 126272 65536 1 0, signBasis% 121152 126272 65536 1 1, by decide +kernel⟩

def radial0001 : Basis := ⟨433472, 443712, 590337, true,
  signBasis% 433472 443712 590337 1 0, signBasis% 433472 443712 590337 1 1, by decide +kernel⟩

def radial0002 : Basis := ⟨484672, 505152, 721665, true,
  signBasis% 484672 505152 721665 1 0, signBasis% 484672 505152 721665 1 1, by decide +kernel⟩

def radial0003 : Basis := ⟨505152, 525632, 787201, true,
  signBasis% 505152 525632 787201 1 0, signBasis% 505152 525632 787201 1 1, by decide +kernel⟩

def radial0004 : Basis := ⟨628032, 648512, 1246465, true,
  signBasis% 628032 648512 1246465 1 0, signBasis% 628032 648512 1246465 1 1, by decide +kernel⟩

def radial0005 : Basis := ⟨648512, 668992, 1312001, true,
  signBasis% 648512 668992 1312001 1 0, signBasis% 648512 668992 1312001 1 1, by decide +kernel⟩


end Stage7C.Sign
