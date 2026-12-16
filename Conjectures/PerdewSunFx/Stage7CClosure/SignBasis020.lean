import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0120 : Basis := ⟨121152, 123712, 65536, false,
  signBasis% 121152 123712 65536 0 0, signBasis% 121152 123712 65536 0 1, by decide +kernel⟩

def radial0121 : Basis := ⟨156992, 167232, 65536, true,
  signBasis% 156992 167232 65536 1 0, signBasis% 156992 167232 65536 1 1, by decide +kernel⟩

def radial0122 : Basis := ⟨167232, 172352, 65536, true,
  signBasis% 167232 172352 65536 1 0, signBasis% 167232 172352 65536 1 1, by decide +kernel⟩

def radial0123 : Basis := ⟨172352, 177472, 65536, false,
  signBasis% 172352 177472 65536 0 0, signBasis% 172352 177472 65536 0 1, by decide +kernel⟩

def radial0124 : Basis := ⟨177472, 182592, 65536, false,
  signBasis% 177472 182592 65536 0 0, signBasis% 177472 182592 65536 0 1, by decide +kernel⟩

def radial0125 : Basis := ⟨182592, 187712, 131072, true,
  signBasis% 182592 187712 131072 1 0, signBasis% 182592 187712 131072 1 1, by decide +kernel⟩


end Stage7C.Sign
