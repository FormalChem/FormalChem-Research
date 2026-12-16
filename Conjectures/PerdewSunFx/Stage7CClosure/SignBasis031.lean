import Stage7CClosure.SignWitness

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def radial0186 : Basis := ⟨167232, 169792, 65536, true,
  signBasis% 167232 169792 65536 1 0, signBasis% 167232 169792 65536 1 1, by decide +kernel⟩

def radial0187 : Basis := ⟨169792, 172352, 65536, true,
  signBasis% 169792 172352 65536 1 0, signBasis% 169792 172352 65536 1 1, by decide +kernel⟩

def radial0188 : Basis := ⟨172352, 174912, 65536, true,
  signBasis% 172352 174912 65536 1 0, signBasis% 172352 174912 65536 1 1, by decide +kernel⟩

def radial0189 : Basis := ⟨174912, 177472, 65536, false,
  signBasis% 174912 177472 65536 0 0, signBasis% 174912 177472 65536 0 1, by decide +kernel⟩

def radial0190 : Basis := ⟨259392, 261952, 196864, true,
  signBasis% 259392 261952 196864 1 0, signBasis% 259392 261952 196864 1 1, by decide +kernel⟩

def radial0191 : Basis := ⟨261952, 264512, 196864, true,
  signBasis% 261952 264512 196864 1 0, signBasis% 261952 264512 196864 1 1, by decide +kernel⟩


end Stage7C.Sign
