import Stage7CClosure.TailTable

namespace Stage7C.Dyad

/-- The tail inputs have units 2⁻³¹, 2⁻³¹, 1 and 2⁻¹⁰⁰, respectively. -/
structure Input where
  left : Nat
  right : Nat
  cut : Nat
  charge : Nat

def Input.a (w : Input) := w.left * 2^321
def Input.b (w : Input) := w.right * 2^321
def Input.u (w : Input) := w.cut * D
def Input.den (w : Input) := w.charge * 2^252

def sq (x : Nat) := mul x x
def cube (x : Nat) := mul (sq x) x
def lsq (x : Nat) := lowMul x x
def half (x : Nat) := lowDiv x (2*D)

def eLeft (u i : Nat) :=
  mul (prefactor i) (decay (half (lowMul (p i) (lsq u))))

def eRight (a b u j : Nat) :=
  mul (mul (prefactor j) (cube b))
    (decay (half (lowMul (lowMul (p j) (lsq a)) (lsq u))))

def ePair (a b u i j : Nat) :=
  let f := lowDiv (lowMul (lowMul (p i) (p j)) (lsq a)) (p i + mul (p j) (sq b))
  mul (min (prefactor i) (mul (prefactor j) (cube b))) (decay (half (lowMul f (lsq u))))

def yLeft (v i : Nat) :=
  mul (div (sq (y i)) (4*piLo*v)) (decay (lowMul (y i) (v*D)))

def yRight (a b v j : Nat) :=
  mul (div (sq (mul (y j) b)) (4*piLo*v)) (decay (lowMul (lowMul (y j) a) (v*D)))

def yPair (a b u i j : Nat) :=
  mul (div (mul (y i) (sq (mul (y j) b))) (4*piLo))
    (decay (lowMul (min (y i) (lowMul (y j) a)) u))

def herm (l r : Nat → Nat) (m : Nat → Nat → Nat) :=
  total (fun i => mul (ec i) (l i)) 8 +
  total (fun j => mul (ec j) (r j)) 8 +
  total (fun i => total (fun j => mul (ep i j) (m i j)) 8) 8

def yuk (l r : Nat → Nat) (m : Nat → Nat → Nat) :=
  total (fun i => mul (gy (i+1) 0) (l i)) 14 +
  total (fun j => mul (gy 0 (j+1)) (r j)) 14 +
  total (fun i => total (fun j => mul (gy (i+1) (j+1)) (m i j)) 14) 14

def zeroCost (b v : Nat) :=
  herm (fun _ => 0) (fun j => mul (sq b) (prefactor j)) (fun _ j => mul (sq b) (prefactor j)) +
  yuk (fun _ => 0) (fun j => div (mul (sq (y j)) b) (4*piLo*v))
    (fun i j => div (mul (mul (y i) (sq (y j))) b) (4*piLo))

def posCost (a b v : Nat) :=
  let u := v*D
  div (herm (eLeft u) (eRight a b u) (ePair a b u) +
    yuk (yLeft v) (yRight a b v) (yPair a b u)) a

def Input.check (w : Input) : Bool :=
  decide (0 < w.cut) && decide
    ((if w.left = 0 then zeroCost w.b w.cut else posCost w.a w.b w.cut) ≤ w.den)

end Stage7C.Dyad
