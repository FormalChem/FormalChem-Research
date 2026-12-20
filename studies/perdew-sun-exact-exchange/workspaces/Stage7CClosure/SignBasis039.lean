import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0234 : Basis := ⟨592192, 597312, 1049601, false,
  signBasis% 592192 597312 1049601 0 0, signBasis% 592192 597312 1049601 0 1, by decide +kernel⟩

def radial0235 : Basis := ⟨663872, 666432, 1312001, true,
  signBasis% 663872 666432 1312001 1 0, signBasis% 663872 666432 1312001 1 1, by decide +kernel⟩

def radial0236 : Basis := ⟨666432, 668992, 1281, true,
  signBasis% 666432 668992 1281 1 0, signBasis% 666432 668992 1281 1 1, by decide +kernel⟩

def radial0237 : Basis := ⟨668992, 671552, 1281, true,
  signBasis% 668992 671552 1281 1 0, signBasis% 668992 671552 1281 1 1, by decide +kernel⟩

def radial0238 : Basis := ⟨671552, 674112, 1281, true,
  signBasis% 671552 674112 1281 1 0, signBasis% 671552 674112 1281 1 1, by decide +kernel⟩

def radial0239 : Basis := ⟨694592, 697152, 1537, false,
  signBasis% 694592 697152 1537 0 0, signBasis% 694592 697152 1537 0 1, by decide +kernel⟩


end Stage7C.Sign
