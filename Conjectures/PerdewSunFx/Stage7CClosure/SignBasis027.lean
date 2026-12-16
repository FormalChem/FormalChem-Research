import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0162 : Basis := ⟨535872, 540992, 852737, true,
  signBasis% 535872 540992 852737 1 0, signBasis% 535872 540992 852737 1 1, by decide +kernel⟩

def radial0163 : Basis := ⟨540992, 546112, 918273, true,
  signBasis% 540992 546112 918273 1 0, signBasis% 540992 546112 918273 1 1, by decide +kernel⟩

def radial0164 : Basis := ⟨643392, 648512, 1246465, false,
  signBasis% 643392 648512 1246465 0 0, signBasis% 643392 648512 1246465 0 1, by decide +kernel⟩

def radial0165 : Basis := ⟨648512, 653632, 1312001, false,
  signBasis% 648512 653632 1312001 0 0, signBasis% 648512 653632 1312001 0 1, by decide +kernel⟩

def radial0166 : Basis := ⟨653632, 658752, 1312001, false,
  signBasis% 653632 658752 1312001 0 0, signBasis% 653632 658752 1312001 0 1, by decide +kernel⟩

def radial0167 : Basis := ⟨658752, 663872, 1312001, false,
  signBasis% 658752 663872 1312001 0 0, signBasis% 658752 663872 1312001 0 1, by decide +kernel⟩


end Stage7C.Sign
