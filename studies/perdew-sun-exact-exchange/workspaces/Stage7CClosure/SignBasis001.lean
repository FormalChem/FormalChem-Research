import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0006 : Basis := ⟨668992, 689472, 1281, true,
  signBasis% 668992 689472 1281 1 0, signBasis% 668992 689472 1281 1 1, by decide +kernel⟩

def radial0007 : Basis := ⟨689472, 709952, 1537, true,
  signBasis% 689472 709952 1537 1 0, signBasis% 689472 709952 1537 1 1, by decide +kernel⟩

def radial0008 : Basis := ⟨709952, 730432, 1538, true,
  signBasis% 709952 730432 1538 1 0, signBasis% 709952 730432 1538 1 1, by decide +kernel⟩

def radial0009 : Basis := ⟨730432, 750912, 1538, true,
  signBasis% 730432 750912 1538 1 0, signBasis% 730432 750912 1538 1 1, by decide +kernel⟩

def radial0010 : Basis := ⟨750912, 771392, 1794, true,
  signBasis% 750912 771392 1794 1 0, signBasis% 750912 771392 1794 1 1, by decide +kernel⟩

def radial0011 : Basis := ⟨771392, 791872, 1794, true,
  signBasis% 771392 791872 1794 1 0, signBasis% 771392 791872 1794 1 1, by decide +kernel⟩


end Stage7C.Sign
