import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0036 : Basis := ⟨761152, 771392, 1794, true,
  signBasis% 761152 771392 1794 1 0, signBasis% 761152 771392 1794 1 1, by decide +kernel⟩

def radial0037 : Basis := ⟨771392, 781632, 1794, true,
  signBasis% 771392 781632 1794 1 0, signBasis% 771392 781632 1794 1 1, by decide +kernel⟩

def radial0038 : Basis := ⟨1529152, 1611072, 7, false,
  signBasis% 1529152 1611072 7 0 0, signBasis% 1529152 1611072 7 0 1, by decide +kernel⟩

def radial0039 : Basis := ⟨1856832, 1938752, 10, false,
  signBasis% 1856832 1938752 10 0 0, signBasis% 1856832 1938752 10 0 1, by decide +kernel⟩

def radial0040 : Basis := ⟨689472, 699712, 1537, true,
  signBasis% 689472 699712 1537 1 0, signBasis% 689472 699712 1537 1 1, by decide +kernel⟩

def radial0041 : Basis := ⟨791872, 802112, 1794, false,
  signBasis% 791872 802112 1794 0 0, signBasis% 791872 802112 1794 0 1, by decide +kernel⟩


end Stage7C.Sign
