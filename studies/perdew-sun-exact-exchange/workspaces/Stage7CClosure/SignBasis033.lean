import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0198 : Basis := ⟨300352, 305472, 262400, true,
  signBasis% 300352 305472 262400 1 0, signBasis% 300352 305472 262400 1 1, by decide +kernel⟩

def radial0199 : Basis := ⟨305472, 310592, 262400, true,
  signBasis% 305472 310592 262400 1 0, signBasis% 305472 310592 262400 1 1, by decide +kernel⟩

def radial0200 : Basis := ⟨310592, 315712, 327936, true,
  signBasis% 310592 315712 327936 1 0, signBasis% 310592 315712 327936 1 1, by decide +kernel⟩

def radial0201 : Basis := ⟨315712, 320832, 327936, true,
  signBasis% 315712 320832 327936 1 0, signBasis% 315712 320832 327936 1 1, by decide +kernel⟩

def radial0202 : Basis := ⟨366912, 369472, 393728, true,
  signBasis% 366912 369472 393728 1 0, signBasis% 366912 369472 393728 1 1, by decide +kernel⟩

def radial0203 : Basis := ⟨369472, 372032, 393728, true,
  signBasis% 369472 372032 393728 1 0, signBasis% 369472 372032 393728 1 1, by decide +kernel⟩


end Stage7C.Sign
