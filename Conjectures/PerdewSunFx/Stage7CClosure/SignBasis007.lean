import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0042 : Basis := ⟨802112, 812352, 2050, false,
  signBasis% 802112 812352 2050 0 0, signBasis% 802112 812352 2050 0 1, by decide +kernel⟩

def radial0043 : Basis := ⟨812352, 822592, 2050, false,
  signBasis% 812352 822592 2050 0 0, signBasis% 812352 822592 2050 0 1, by decide +kernel⟩

def radial0044 : Basis := ⟨853312, 863552, 2306, false,
  signBasis% 853312 863552 2306 0 0, signBasis% 853312 863552 2306 0 1, by decide +kernel⟩

def radial0045 : Basis := ⟨863552, 873792, 2306, false,
  signBasis% 863552 873792 2306 0 0, signBasis% 863552 873792 2306 0 1, by decide +kernel⟩

def radial0046 : Basis := ⟨1201472, 1242432, 4356, true,
  signBasis% 1201472 1242432 4356 1 0, signBasis% 1201472 1242432 4356 1 1, by decide +kernel⟩

def radial0047 : Basis := ⟨1242432, 1283392, 4869, true,
  signBasis% 1242432 1283392 4869 1 0, signBasis% 1242432 1283392 4869 1 1, by decide +kernel⟩


end Stage7C.Sign
