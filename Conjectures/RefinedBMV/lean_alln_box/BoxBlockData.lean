import BoxKernelData

namespace RefinedBMV.AllNCubic.Interior

def boxLaneBlock (w slots start length : ℕ) (z : ℤ) : ℤ :=
  ((z+boxLaneBias w slots)/((1 <<< (w*start):ℕ):ℤ)) % ((1 <<< (w*length):ℕ):ℤ)

def boxBlockDigit (w j : ℕ) (v : ℤ) : ℤ :=
  let b : ℤ := (1 <<< w:ℕ)
  (v/((1 <<< (w*j):ℕ):ℤ))%b-b/2

end RefinedBMV.AllNCubic.Interior
