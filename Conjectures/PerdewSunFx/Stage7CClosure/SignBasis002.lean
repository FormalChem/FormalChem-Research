import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0012 : Basis := ⟨791872, 812352, 1794, false,
  signBasis% 791872 812352 1794 0 0, signBasis% 791872 812352 1794 0 1, by decide +kernel⟩

def radial0013 : Basis := ⟨812352, 832832, 2050, false,
  signBasis% 812352 832832 2050 0 0, signBasis% 812352 832832 2050 0 1, by decide +kernel⟩

def radial0014 : Basis := ⟨832832, 853312, 2050, false,
  signBasis% 832832 853312 2050 0 0, signBasis% 832832 853312 2050 0 1, by decide +kernel⟩

def radial0015 : Basis := ⟨853312, 873792, 2306, false,
  signBasis% 853312 873792 2306 0 0, signBasis% 853312 873792 2306 0 1, by decide +kernel⟩

def radial0016 : Basis := ⟨1856832, 1897792, 10, true,
  signBasis% 1856832 1897792 10 1 0, signBasis% 1856832 1897792 10 1 1, by decide +kernel⟩

def radial0017 : Basis := ⟨1897792, 1938752, 11, true,
  signBasis% 1897792 1938752 11 1 0, signBasis% 1897792 1938752 11 1 1, by decide +kernel⟩


end Stage7C.Sign
