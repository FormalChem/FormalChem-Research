import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0132 : Basis := ⟨730432, 740672, 1538, false,
  signBasis% 730432 740672 1538 0 0, signBasis% 730432 740672 1538 0 1, by decide +kernel⟩

def radial0133 : Basis := ⟨740672, 750912, 1538, false,
  signBasis% 740672 750912 1538 0 0, signBasis% 740672 750912 1538 0 1, by decide +kernel⟩

def radial0134 : Basis := ⟨761152, 771392, 1794, false,
  signBasis% 761152 771392 1794 0 0, signBasis% 761152 771392 1794 0 1, by decide +kernel⟩

def radial0135 : Basis := ⟨976192, 996672, 2819, false,
  signBasis% 976192 996672 2819 0 0, signBasis% 976192 996672 2819 0 1, by decide +kernel⟩

def radial0136 : Basis := ⟨996672, 1017152, 3075, false,
  signBasis% 996672 1017152 3075 0 0, signBasis% 996672 1017152 3075 0 1, by decide +kernel⟩

def radial0137 : Basis := ⟨1119552, 1160512, 3844, false,
  signBasis% 1119552 1160512 3844 0 0, signBasis% 1119552 1160512 3844 0 1, by decide +kernel⟩


end Stage7C.Sign
