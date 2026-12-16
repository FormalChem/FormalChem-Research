import Stage7CClosure.PhaseRadix
import Stage7CClosure.SignedFactors

namespace Stage7C.Phase
set_option exponentiation.threshold 1024

abbrev Box := Signed.Range
abbrev point := Signed.point
def mul (x y : Box) := (x.prod y).down unit
def div (x y : Box) :=
  let lo := if x.lo < 0 then y.lo else y.hi
  let hi := if x.hi < 0 then y.hi else y.lo
  Signed.Range.mk (x.lo * unit / lo) (-(-x.hi * unit / hi))
def one := point unit
def powers (x : Box) : Nat → Box
  | 0 => one
  | n+1 => mul (powers x n) x
def series (x : Box) (f : Nat → Box) (a : Nat) : Nat → Box
  | 0 => point 0
  | n+1 => (f a).add (mul x (series x f (a+1) n))

def circle : Box :=
  ⟨4591442807048218921384805199743311128454155010716 * 2^96,
   4591442807048218921384805199743311128454155024428 * 2^96⟩

def rat (a : Int) (b : Nat) : Box := (point (a*unit)).down b
def gaussianRate (i : Nat) := point (↑(pN i * 2^221 : Nat))
def screenRate (i : Nat) := point (↑(yN i * 2^221 : Nat))

def root (n : Nat) : Nat :=
  let s := Nat.rec (1 <<< ((n.log2+2)/2)) (fun _ x => (x+n/x)/2) 10
  if s*s ≤ n ∧ n < (s+1)*(s+1) then s else Nat.sqrt n

def sqrt (x : Box) : Box :=
  ⟨root (x.lo.toNat*unit), root (x.hi.toNat*unit)+1⟩

def pref (p : Box) :=
  let t := div p circle
  mul t (sqrt t)

def expBall (r : Box) : Box :=
  let a := r.lo.toNat
  let b := r.hi.toNat
  if a ≥ 256*unit then ⟨0,1⟩ else
    let z := Radix.estimate a
    let hi := z+2^30
    ⟨↑(z-(2^30+hi*(b-a)/unit+1) : Nat),hi⟩

def oddSum (z : Box) := Signed.sum (fun j => (powers z (2*j+1)).down (2*j+1)) 44
def logUnit (x : Box) :=
  let z := div (x.sub one) (x.add one)
  let s := oddSum z
  Signed.Range.scale ⟨s.lo,s.hi+2*(powers z 89).hi⟩ 2
def nlog (x : Nat) :=
  let n := x.log2
  ((logUnit (point (2*unit))).scale (256-n)).sub (logUnit (rat x (2^n)))
def logBox (t : Box) : Box := ⟨(nlog t.hi.toNat).lo,(nlog t.lo.toNat).hi⟩

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n
def double (z : Box) : Nat → Box
  | 0 => z
  | n+1 => let v := double z n; ((mul v v).scale 2).sub one
def cosApprox (x : Box) :=
  let y := x.down (2^12)
  let p := powers (mul y y)
  let z := Signed.sum (fun j =>
    let v := (p j).down (factorial (2*j))
    if j % 2 == 0 then v else v.neg) 16
  double (z.inflate (p 16).hi.toNat) 12
def cosBox (x : Box) : Box :=
  if x.radius ≤ 4096*unit then
    let r := cosApprox x
    ⟨max (-↑unit) r.lo, min (↑unit) r.hi⟩
  else ⟨-↑unit,↑unit⟩

def node (i : Nat) := (one.add (cosBox ((circle.scale i).down 16))).down 2
def physical (a b : Box) (i : Nat) := a.add (mul (b.sub a) (node i))
def phase (t : Box) (w : Nat) :=
  let x := ((logBox t).scale w).down 8
  (cosBox x, cosBox ((circle.down 2).sub x))

end Stage7C.Phase
