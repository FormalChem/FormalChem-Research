import Stage7CClosure.SignedEval

namespace Stage7C.Dyad

/-- Bounds for the terms with a radial factor on the right. The left
contact column has already been removed, including its sign. -/
def gaussRest (g a b c : Nat) :=
  total (fun j => mul (contact j) (mul (mul (prefactor j) (cube b))
    (taper (half (lowMul (lowMul (p j) (lsq a)) (lsq c)))))) 8 +
  total (fun i => total (fun j =>
    let f := lowDiv (lowMul (lowMul (p i) (p j)) (lsq a)) (p i + mul (p j) (sq a))
    mul (amplitude g i j) (mul (min (prefactor i) (mul (prefactor j) (cube b)))
      (taper (half (lowMul f (lsq c)))))) 8) 8

def yukRest (a b c : Nat) :=
  total (fun i => total (fun j =>
    let x := y i
    let l := lowMul (y j) a
    let r := mul (y j) b
    let z := max D (lowMul (separation x l r) c)
    let w := div (mul (sq x) (sq r)) (lowMul (4*piLo) (x+l))
    mul (gy (i+1) (j+1)) (div (mul w (taper (lowMul (min x l) c))) z)) 14) 14

def yukSingle (a b c : Nat) :=
  total (fun j => mul (gy 0 (j+1)) (mul (div (sq (mul (y j) b)) (4*piLo))
    (taper (lowMul (lowMul (y j) a) c)))) 14

def rest (g a b c d : Nat) :=
  mul d (gaussRest g a b c) + (yukSingle a b c + mul d (yukRest a b c))

end Stage7C.Dyad

namespace Stage7C.Signed

def alpha : Range := point (51222766366769 * 2^82)

def residual (s : Span) (u : Range) (cost : Int) :=
  let t : Range := ⟨s.a,s.b⟩
  let one := point unit
  let charge := (point (direct s u).hi).add (point cost)
  let m := one.sub ((alpha.mul (one.add t)).mul u)
  (t.mul t).mul ((t.mul m).add (charge.scale 2))

def rect (s : Span) (g c d h q : Nat) (tight : Bool) :=
  let k := Dyad.rest g (s.a*2^224) (s.b*2^224) (if tight then Dyad.radial c else 0) (Dyad.radial d)
  let u : Range := ⟨↑(c*2^111 : Nat),↑(d*2^111 : Nat)⟩
  decide ((residual s u (↑(k / 2^224 + 1 : Nat))).hi + (↑q : Int) * 2^28 ≤ (↑h : Int)*2^8)

end Stage7C.Signed
