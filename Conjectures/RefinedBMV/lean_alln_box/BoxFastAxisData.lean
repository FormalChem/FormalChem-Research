import BoxKernelData

namespace RefinedBMV.AllNCubic.Interior

/-- The gap-normalized power evaluated at an integer epsilon. -/
def boxDifferenceWord (r b : ℤ) (k : ℕ) : ℕ → ℕ → ℤ
  | 0, u => (r-3*b*(u:ℤ))^k
  | d+1, u => boxDifferenceWord r b k d u - boxDifferenceWord r b k d (u+1)

def boxFullAxisWord (r b : ℤ) (cap k d u : ℕ) : ℤ :=
  (cap.factorial : ℤ)*boxDifferenceWord r b k d u / ((k.factorial:ℤ)*b^d)

def boxFastPrefixWord (r b : ℤ) (cap k d u D : ℕ) : ℤ :=
  let m := b^(D+1)
  (boxFullAxisWord r b cap k d u+m/2)%m-m/2

end RefinedBMV.AllNCubic.Interior
