import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0264 : Basis := ⟨146752, 151872, 65536, false,
  signBasis% 146752 151872 65536 0 0, signBasis% 146752 151872 65536 0 1, by decide +kernel⟩

def radial0265 : Basis := ⟨151872, 156992, 65536, false,
  signBasis% 151872 156992 65536 0 0, signBasis% 151872 156992 65536 0 1, by decide +kernel⟩

def radial0266 : Basis := ⟨54592, 57152, 0, true,
  signBasis% 54592 57152 0 1 0, signBasis% 54592 57152 0 1 1, by decide +kernel⟩

def radial0267 : Basis := ⟨57152, 59712, 0, true,
  signBasis% 57152 59712 0 1 0, signBasis% 57152 59712 0 1 1, by decide +kernel⟩

def radial0268 : Basis := ⟨59712, 62272, 0, false,
  signBasis% 59712 62272 0 0 0, signBasis% 59712 62272 0 0 1, by decide +kernel⟩

def radial0269 : Basis := ⟨62272, 64832, 0, true,
  signBasis% 62272 64832 0 1 0, signBasis% 62272 64832 0 1 1, by decide +kernel⟩


end Stage7C.Sign
