import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0060 : Basis := ⟨126272, 128832, 65536, true,
  signBasis% 126272 128832 65536 1 0, signBasis% 126272 128832 65536 1 1, by decide +kernel⟩

def radial0061 : Basis := ⟨128832, 131392, 65536, false,
  signBasis% 128832 131392 65536 0 0, signBasis% 128832 131392 65536 0 1, by decide +kernel⟩

def radial0062 : Basis := ⟨188992, 190272, 131072, false,
  signBasis% 188992 190272 131072 0 0, signBasis% 188992 190272 131072 0 1, by decide +kernel⟩

def radial0063 : Basis := ⟨190272, 192832, 131072, false,
  signBasis% 190272 192832 131072 0 0, signBasis% 190272 192832 131072 0 1, by decide +kernel⟩

def radial0064 : Basis := ⟨192832, 197952, 131072, false,
  signBasis% 192832 197952 131072 0 0, signBasis% 192832 197952 131072 0 1, by decide +kernel⟩

def radial0065 : Basis := ⟨341312, 351552, 393472, true,
  signBasis% 341312 351552 393472 1 0, signBasis% 341312 351552 393472 1 1, by decide +kernel⟩


end Stage7C.Sign
