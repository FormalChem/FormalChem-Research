import Stage7CClosure.AdaptiveGrid

namespace Stage7C.Adaptive.Packed
open Signed Factored

/-- A product limb has room for the full convolution of 70 unsigned
192-bit coordinates, even before the central coefficient is extracted. -/
def base := 2^400
def width := 2^192
def left (f : Nat → Nat) := total (fun i => f i * base^i) 70
def right (f : Nat → Nat) := total (fun i => f i * base^(69-i)) 70
def product (x y : Nat) : Int := ↑(x*y/base^69 % base)

def posHi (x : Range) := (max x.lo x.hi).toNat
def posLo (x : Range) := (min x.lo x.hi).toNat
def negHi (x : Range) := (-(min x.lo x.hi)).toNat
def negLo (x : Range) := (-(max x.lo x.hi)).toNat

structure Words where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def make (pack : (Nat → Nat) → Nat) (f : Nat → Range) : Words :=
  ⟨pack (posHi ∘ f),pack (posLo ∘ f),pack (negHi ∘ f),pack (negLo ∘ f)⟩

def bounded (f : Nat → Range) := each (fun i => decide ((f i).radius ≤ width)) 70

def dot (x y : Words) : Range :=
  let lower := product x.b y.b + product x.d y.d - product x.a y.c - product x.c y.a
  let upper := product x.a y.a + product x.c y.c - product x.b y.d - product x.d y.b
  (Range.down ⟨lower,upper⟩ unit).inflate 70

def coord (code : Nat) (row : Coeff) (k : Nat) :=
  if k < 56 then General.translated row code (k/7) (k%7) else coeff row k 0

def valid (code : Nat) : List Coeff → List Words → Bool
  | [], [] => true
  | r::rs, w::ws =>
    let f := coord code r
    let x := make right f
    bounded f && x.a == w.a && x.b == w.b && x.c == w.c && x.d == w.d && valid code rs ws
  | _,_ => false

def products (p q : Words) : Nat → List Words → List (Range × Range) → Bool
  | _,[],[] => true
  | j,w::ws,y::ys =>
    inside ((dot p w).scale (64^j)) y.1 &&
    inside ((dot q w).scale (64^j)) y.2 && products p q (j+1) ws ys
  | _,_,_ => false

end Stage7C.Adaptive.Packed
