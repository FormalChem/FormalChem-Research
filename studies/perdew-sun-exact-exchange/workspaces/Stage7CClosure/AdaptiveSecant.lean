import Stage7CClosure.AdaptiveYData

namespace Stage7C.Adaptive
open Signed Factored

def atRate (x : Nat) := decay ((point x).down (2^52))

/-- Both screening endpoints have the same fixed denominator, including
the confluent case. The two exponentials are shared across the grid. -/
def quotientAt (x y : Nat) :=
  let a := min x y
  let b := max x y
  if a = b then atRate a else (((atRate a).sub (atRate b)).scale (2^180)).down (b-a)

def hull (a b : Range) : Range := ⟨a.lo,b.hi⟩

def fracAt (b i j : Nat) :=
  (point (↑(yN j*b*unit:Nat):Int)).down (yN i*unit+yN j*b)

def pointPair (a c i j : Nat) := quotientAt (yN i*unit*c) (yN j*a*c)

def precise (a b c d j : Nat) :=
  let r := hull (quotientAt 0 (yN j*b*d)) (quotientAt 0 (yN j*a*c))
  let e := sum (fun i =>
    let z := hull (fracAt a i j) (fracAt b i j)
    let q := hull (pointPair b d i j) (pointPair a c i j)
    (entryY screening a b (i+1) j).mul (z.mul q)) 14
  ((((entryY screening a b 0 j).neg).mul r).add e).mul (cubeY j)

def preciseY (a b c d : Nat) := (sum (precise a b c d) 14).hi

end Stage7C.Adaptive
