import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0192 : Basis := ⟨264512, 267072, 196864, true,
  signBasis% 264512 267072 196864 1 0, signBasis% 264512 267072 196864 1 1, by decide +kernel⟩

def radial0193 : Basis := ⟨267072, 269632, 196864, true,
  signBasis% 267072 269632 196864 1 0, signBasis% 267072 269632 196864 1 1, by decide +kernel⟩

def radial0194 : Basis := ⟨279872, 282432, 262400, true,
  signBasis% 279872 282432 262400 1 0, signBasis% 279872 282432 262400 1 1, by decide +kernel⟩

def radial0195 : Basis := ⟨282432, 284992, 262400, true,
  signBasis% 282432 284992 262400 1 0, signBasis% 282432 284992 262400 1 1, by decide +kernel⟩

def radial0196 : Basis := ⟨284992, 287552, 262400, true,
  signBasis% 284992 287552 262400 1 0, signBasis% 284992 287552 262400 1 1, by decide +kernel⟩

def radial0197 : Basis := ⟨287552, 290112, 262400, true,
  signBasis% 287552 290112 262400 1 0, signBasis% 287552 290112 262400 1 1, by decide +kernel⟩


end Stage7C.Sign
