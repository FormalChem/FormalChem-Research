import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0282 : Basis := ⟨3392, 4032, 0, false,
  signBasis% 3392 4032 0 0 0, signBasis% 3392 4032 0 0 1, by decide +kernel⟩


end Stage7C.Sign
