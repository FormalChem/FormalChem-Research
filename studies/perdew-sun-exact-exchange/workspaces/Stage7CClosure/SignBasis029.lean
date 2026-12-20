import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0174 : Basis := ⟨699712, 704832, 1537, false,
  signBasis% 699712 704832 1537 0 0, signBasis% 699712 704832 1537 0 1, by decide +kernel⟩

def radial0175 : Basis := ⟨704832, 709952, 1537, false,
  signBasis% 704832 709952 1537 0 0, signBasis% 704832 709952 1537 0 1, by decide +kernel⟩

def radial0176 : Basis := ⟨781632, 791872, 1794, false,
  signBasis% 781632 791872 1794 0 0, signBasis% 781632 791872 1794 0 1, by decide +kernel⟩

def radial0177 : Basis := ⟨914752, 924992, 2562, false,
  signBasis% 914752 924992 2562 0 0, signBasis% 914752 924992 2562 0 1, by decide +kernel⟩

def radial0178 : Basis := ⟨1017152, 1037632, 3075, false,
  signBasis% 1017152 1037632 3075 0 0, signBasis% 1017152 1037632 3075 0 1, by decide +kernel⟩

def radial0179 : Basis := ⟨1037632, 1058112, 3331, false,
  signBasis% 1037632 1058112 3331 0 0, signBasis% 1037632 1058112 3331 0 1, by decide +kernel⟩


end Stage7C.Sign
