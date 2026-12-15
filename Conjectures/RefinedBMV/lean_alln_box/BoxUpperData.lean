import BoxFastSourceData

namespace RefinedBMV.AllNCubic.Interior
open Finset

def boxAtUpperWeight {s} (S : BoxIndexedSource s) (b : Array ℤ) (prec j : ℕ) : ℤ :=
  (S.terms.map fun a => if a.q=j then b[a.beta]?.getD 0 *
    boxCeilDiv (((2^prec:ℕ):ℤ)*|a.weight|) ((22^a.eps:ℕ):ℤ) else 0).sum

def boxAtUpperValue (g : Array ℤ) (q : Array (Array ℤ)) (n prec l : ℕ) : ℤ :=
  boxCeilDiv (∑ i ∈ range n, g[i]?.getD 0*((q[i]?.getD #[])[l]?.getD 0)) (((2^prec:ℕ):ℤ)^2)

end RefinedBMV.AllNCubic.Interior
