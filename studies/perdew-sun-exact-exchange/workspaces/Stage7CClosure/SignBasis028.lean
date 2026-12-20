import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0168 : Basis := ⟨663872, 668992, 1281, false,
  signBasis% 663872 668992 1281 0 0, signBasis% 663872 668992 1281 0 1, by decide +kernel⟩

def radial0169 : Basis := ⟨668992, 674112, 1281, false,
  signBasis% 668992 674112 1281 0 0, signBasis% 668992 674112 1281 0 1, by decide +kernel⟩

def radial0170 : Basis := ⟨674112, 679232, 1281, false,
  signBasis% 674112 679232 1281 0 0, signBasis% 674112 679232 1281 0 1, by decide +kernel⟩

def radial0171 : Basis := ⟨679232, 684352, 1281, false,
  signBasis% 679232 684352 1281 0 0, signBasis% 679232 684352 1281 0 1, by decide +kernel⟩

def radial0172 : Basis := ⟨684352, 689472, 1281, false,
  signBasis% 684352 689472 1281 0 0, signBasis% 684352 689472 1281 0 1, by decide +kernel⟩

def radial0173 : Basis := ⟨689472, 694592, 1537, false,
  signBasis% 689472 694592 1537 0 0, signBasis% 689472 694592 1537 0 1, by decide +kernel⟩


end Stage7C.Sign
