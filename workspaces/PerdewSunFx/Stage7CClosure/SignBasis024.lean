import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0144 : Basis := ⟨277312, 279872, 262400, true,
  signBasis% 277312 279872 262400 1 0, signBasis% 277312 279872 262400 1 1, by decide +kernel⟩

def radial0145 : Basis := ⟨341312, 346432, 327936, true,
  signBasis% 341312 346432 327936 1 0, signBasis% 341312 346432 327936 1 1, by decide +kernel⟩

def radial0146 : Basis := ⟨346432, 351552, 393472, true,
  signBasis% 346432 351552 393472 1 0, signBasis% 346432 351552 393472 1 1, by decide +kernel⟩

def radial0147 : Basis := ⟨351552, 356672, 393472, true,
  signBasis% 351552 356672 393472 1 0, signBasis% 351552 356672 393472 1 1, by decide +kernel⟩

def radial0148 : Basis := ⟨356672, 361792, 393472, true,
  signBasis% 356672 361792 393472 1 0, signBasis% 356672 361792 393472 1 1, by decide +kernel⟩

def radial0149 : Basis := ⟨361792, 366912, 393728, true,
  signBasis% 361792 366912 393728 1 0, signBasis% 361792 366912 393728 1 1, by decide +kernel⟩


end Stage7C.Sign
