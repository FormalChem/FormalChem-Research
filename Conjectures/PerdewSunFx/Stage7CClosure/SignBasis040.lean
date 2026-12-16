import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0240 : Basis := ⟨697152, 699712, 1537, false,
  signBasis% 697152 699712 1537 0 0, signBasis% 697152 699712 1537 0 1, by decide +kernel⟩

def radial0241 : Basis := ⟨699712, 702272, 1537, false,
  signBasis% 699712 702272 1537 0 0, signBasis% 699712 702272 1537 0 1, by decide +kernel⟩

def radial0242 : Basis := ⟨702272, 704832, 1537, true,
  signBasis% 702272 704832 1537 1 0, signBasis% 702272 704832 1537 1 1, by decide +kernel⟩

def radial0243 : Basis := ⟨704832, 707392, 1537, true,
  signBasis% 704832 707392 1537 1 0, signBasis% 704832 707392 1537 1 1, by decide +kernel⟩

def radial0244 : Basis := ⟨707392, 709952, 1537, true,
  signBasis% 707392 709952 1537 1 0, signBasis% 707392 709952 1537 1 1, by decide +kernel⟩

def radial0245 : Basis := ⟨720192, 725312, 1538, false,
  signBasis% 720192 725312 1538 0 0, signBasis% 720192 725312 1538 0 1, by decide +kernel⟩


end Stage7C.Sign
