import Stage7CClosure.FullEval

namespace Stage7C.General
open Signed Factored

/-- Translate each degree-six basis to an integer near its radial argument.
A zero pivot leaves the corresponding seven columns unchanged. -/
def pivot (code i : Nat) := limb code 8 i

def multiplier (r k l : Nat) := Nat.choose l k * r^(l-k)

def translated (row : Coeff) (code i k : Nat) :=
  let r := pivot code i
  if r = 0 then coeff row (7*i+k) 0 else
    sum (fun l => (coeff row (7*i+l) 0).scale (multiplier r k l)) 7

def basis (code : Nat) (u : Jet) (i k : Nat) :=
  let x := (u.mul u).times (pVal i)
  let h := (x.times (point (unit/2:Nat))).decay
  let z := x.add (constJ (point (↑(pivot code i * unit : Nat) : Int)).neg)
  (((u.mul (z.pow k)).mul h).mul h).times (pPref i)

def validAt (code : Nat) (p : Cache) (u : Jet) :=
  each (fun i => each (fun k => fits p (7*i+k) (basis code u i k)) 7) 8 &&
  each (fun i => fits p (56+i) (yBasis u i)) 14

def inner (code : Nat) (row data : Coeff) :=
  (sum (fun i => sum (fun k => (load data (7*i+k)).mul (translated row code i k)) 7) 8).add
    (sum (fun i => (load data (56+i)).mul (coeff row (56+i) 0)) 14)

def productsAt (code : Nat) (v : Cache) : Nat → List Coeff → List (Range × Range) → Bool
  | _,[],[] => true
  | j,x::xs,y::ys =>
    inside ((inner code x v.endpoint).scale (64^j)) y.1 &&
    inside ((inner code x v.secant).scale (64^j)) y.2 && productsAt code v (j+1) xs ys
  | _,_,_ => false

end Stage7C.General
