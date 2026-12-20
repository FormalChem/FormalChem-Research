import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0078 : Basis := ⟨300352, 310592, 262400, true,
  signBasis% 300352 310592 262400 1 0, signBasis% 300352 310592 262400 1 1, by decide +kernel⟩

def radial0079 : Basis := ⟨310592, 320832, 327936, true,
  signBasis% 310592 320832 327936 1 0, signBasis% 310592 320832 327936 1 1, by decide +kernel⟩

def radial0080 : Basis := ⟨320832, 331072, 327936, true,
  signBasis% 320832 331072 327936 1 0, signBasis% 320832 331072 327936 1 1, by decide +kernel⟩

def radial0081 : Basis := ⟨331072, 341312, 327936, true,
  signBasis% 331072 341312 327936 1 0, signBasis% 331072 341312 327936 1 1, by decide +kernel⟩

def radial0082 : Basis := ⟨372032, 377152, 393728, true,
  signBasis% 372032 377152 393728 1 0, signBasis% 372032 377152 393728 1 1, by decide +kernel⟩

def radial0083 : Basis := ⟨377152, 382272, 459264, true,
  signBasis% 377152 382272 459264 1 0, signBasis% 377152 382272 459264 1 1, by decide +kernel⟩


end Stage7C.Sign
