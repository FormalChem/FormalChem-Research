import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0126 : Basis := ⟨228672, 238912, 196864, true,
  signBasis% 228672 238912 196864 1 0, signBasis% 228672 238912 196864 1 1, by decide +kernel⟩

def radial0127 : Basis := ⟨238912, 249152, 196864, true,
  signBasis% 238912 249152 196864 1 0, signBasis% 238912 249152 196864 1 1, by decide +kernel⟩

def radial0128 : Basis := ⟨607552, 617792, 1115137, false,
  signBasis% 607552 617792 1115137 0 0, signBasis% 607552 617792 1115137 0 1, by decide +kernel⟩

def radial0129 : Basis := ⟨648512, 658752, 1312001, false,
  signBasis% 648512 658752 1312001 0 0, signBasis% 648512 658752 1312001 0 1, by decide +kernel⟩

def radial0130 : Basis := ⟨658752, 668992, 1312001, false,
  signBasis% 658752 668992 1312001 0 0, signBasis% 658752 668992 1312001 0 1, by decide +kernel⟩

def radial0131 : Basis := ⟨720192, 730432, 1538, false,
  signBasis% 720192 730432 1538 0 0, signBasis% 720192 730432 1538 0 1, by decide +kernel⟩


end Stage7C.Sign
