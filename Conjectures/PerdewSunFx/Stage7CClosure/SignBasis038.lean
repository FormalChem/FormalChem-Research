import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0228 : Basis := ⟨500032, 502592, 787201, true,
  signBasis% 500032 502592 787201 1 0, signBasis% 500032 502592 787201 1 1, by decide +kernel⟩

def radial0229 : Basis := ⟨502592, 505152, 787201, true,
  signBasis% 502592 505152 787201 1 0, signBasis% 502592 505152 787201 1 1, by decide +kernel⟩

def radial0230 : Basis := ⟨505152, 507712, 787201, true,
  signBasis% 505152 507712 787201 1 0, signBasis% 505152 507712 787201 1 1, by decide +kernel⟩

def radial0231 : Basis := ⟨507712, 510272, 787201, true,
  signBasis% 507712 510272 787201 1 0, signBasis% 507712 510272 787201 1 1, by decide +kernel⟩

def radial0232 : Basis := ⟨581952, 587072, 1049601, false,
  signBasis% 581952 587072 1049601 0 0, signBasis% 581952 587072 1049601 0 1, by decide +kernel⟩

def radial0233 : Basis := ⟨587072, 592192, 1049601, false,
  signBasis% 587072 592192 1049601 0 0, signBasis% 587072 592192 1049601 0 1, by decide +kernel⟩


end Stage7C.Sign
