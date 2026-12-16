import Stage7CClosure.PhaseRows

namespace Stage7C.Phase.Vector
set_option exponentiation.threshold 1024

/-- A signed matrix entry occupies one radix digit. The sign of a Gram
entry is tested before multiplication by a phase endpoint. -/
def base : Nat := 2^416
def digit : Nat := 2^144
def bias : Nat := 2^410
def shift (n : Nat) := Nat.shiftLeft 1 (Nat.mul 416 n)
def ones (n : Nat) := Nat.div (Nat.sub (shift n) 1) (base-1)
def lane (x k : Nat) := Nat.mod (Nat.shiftRight x (Nat.mul 416 k)) base

def positive (n : Nat) (x : Int) :=
  let h := digit * ones n
  let a := (x + h).toNat
  let s := Nat.land a h
  Nat.land a (Nat.sub s (Nat.shiftRight s 144))

def line (b : Int) (f : Nat → Int) (s : Nat) : Nat → Int
  | 0 => 0
  | k+1 => f s + b * line b f (s+1) k

/-- Strides n and 1 put each entry of the outer product in a distinct digit. -/
def outer (n : Nat) (r : Row) :=
  let x := line (shift n) (Signed.re r) 0 n
  let y := line (shift n) (Signed.im r) 0 n
  let u := line base (Signed.re r) 0 n
  let v := line base (Signed.im r) 0 n
  (x*u+y*v,x*v-y*u)

def packed (n : Nat) (b : Block) (im : Bool) :=
  Signed.isum (fun i =>
    let z := outer n (row b i)
    if im then z.2 else z.1) b.rows.length

def times (n : Nat) (w : Box) (x : Int) : Box :=
  let p : Int := positive (n*n) x
  let q : Int := positive (n*n) (-x)
  ⟨w.lo*p-w.hi*q,w.hi*p-w.lo*q⟩

abbrev Bank := Nat → Bool → Int

def combine (n : Nat) (bs : List Block) (bank : Bank) (a : Box) :=
  let v := waves bs a
  let y := Signed.sum (fun i =>
    (times n (v i).1 (bank i false)).add (times n (v i).2 (bank i true))) bs.length
  let extra := bias * ones (n*n)
  ((y.lo+extra).toNat,(y.hi+extra).toNat)

def entry (n : Nat) (p : Nat × Nat) (i j : Nat) : Box :=
  let k := j+n*i
  let b : Box := ⟨(lane p.1 k : Int)-bias,(lane p.2 k : Int)-bias⟩
  b.down (2^104)

end Stage7C.Phase.Vector
