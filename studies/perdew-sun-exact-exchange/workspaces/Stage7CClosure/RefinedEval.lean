import Stage7CClosure.InteriorGrid
import Stage7CClosure.RadialWeights

namespace Stage7C.Dyad

def taper (x : Nat) :=
  if 260*D ≤ x then 1 else squares (up (D*D*2^18) (D*2^18+x)) 18

def powUp (x : Nat) : Nat → Nat
  | 0 => D
  | k+1 => mul (powUp x k) x

def contact (i : Nat) := total (fun k => radialWeight (here i k) 0) 7

/-- The two powers in a Hermite pair suppress different orders. Keep
both before summing, sharing the resulting coefficient across the strip. -/
def interaction (a b i j : Nat) :=
  let x := p i
  let y := p j
  let den := x + lowMul y (lsq a)
  let r := div (mul y (sq b)) (x + lowMul y (lsq b))
  let s := div x den
  total (fun k => total (fun l =>
    mul (radialWeight (here i k) (here j l)) (mul (powUp r k) (powUp s l))) 7) 7

/-- A strip-wide upper bound in units of 2⁻⁶⁴. -/
def amplitude (g i j : Nat) := limb g 112 (8*i+j) * 2^288

def amplitudesOK (a b g : Nat) :=
  each (fun i => each (fun j => decide (interaction a b i j ≤ amplitude g i j)) 8) 8

def gaussianCost (g a b c : Nat) :=
  total (fun i => mul (contact i)
    (mul (prefactor i) (taper (half (lowMul (p i) (lsq c)))))) 8 +
  total (fun j => mul (contact j) (mul (mul (prefactor j) (cube b))
    (taper (half (lowMul (lowMul (p j) (lsq a)) (lsq c)))))) 8 +
  total (fun i => total (fun j =>
    let f := lowDiv (lowMul (lowMul (p i) (p j)) (lsq a)) (p i + mul (p j) (sq a))
    mul (amplitude g i j) (mul (min (prefactor i) (mul (prefactor j) (cube b)))
      (taper (half (lowMul f (lsq c)))))) 8) 8

def separation (x l r : Nat) := max (x-r) (l-x)

/-- The integral defining the confluent factor is at most one, and
at most the reciprocal of a positive lower bound on its argument. -/
def yukCost (a b c : Nat) :=
  let v := lowMul (4*piLo) c
  yuk (fun i => mul (div (sq (y i)) v) (taper (lowMul (y i) c)))
    (fun j => mul (div (sq (mul (y j) b)) v) (taper (lowMul (lowMul (y j) a) c)))
    (fun i j =>
      let x := y i
      let l := lowMul (y j) a
      let r := mul (y j) b
      let z := max D (lowMul (separation x l r) c)
      let w := div (mul (sq x) (sq r)) (lowMul (4*piLo) (x+l))
      div (mul w (taper (lowMul (min x l) c))) z)

def refinedCost (g a b c : Nat) := div (gaussianCost g a b c + yukCost a b c) a

def refined (g a b c d h q : Nat) :=
  let K := refinedCost g a b c
  decide (0 < lowMul (4*piLo) c) && corner a c a K h q && corner a d a K h q &&
    corner b c a K h q && corner b d a K h q

end Stage7C.Dyad
