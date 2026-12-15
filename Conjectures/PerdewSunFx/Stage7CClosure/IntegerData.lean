import Stage7CClosure.Geometry

namespace Stage7C

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def each (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => each f n && f n

/-- Phasor frequency in eighths. Each row carries the contact amplitude
followed by the radial coefficients, in units of 2⁻⁵². -/
structure Row where
  re : Nat
  im : Nat
  negRe : Nat
  negIm : Nat
  upper : Nat

def Row.x (r : Row) (i : Nat) := limb r.re 64 i
def Row.y (r : Row) (i : Nat) := limb r.im 64 i
def Row.mag (r : Row) (i : Nat) := limb r.upper 64 i
def Row.wt (r : Row) (i : Nat) := r.x i ^ 2 + r.y i ^ 2
def Row.norms (r : Row) (n : Nat) :=
  each (fun i => decide (r.wt i ≤ r.mag i ^ 2)) n

structure Block where
  freq : Nat
  rows : List Row

def row (b : Block) (l : Nat) : Row := b.rows[l]?.getD ⟨0,0,0,0,0⟩
def block (bs : List Block) (i : Nat) := bs[i]?.getD ⟨0,[]⟩
def mass (bs : List Block) := total (fun b =>
  total (fun l => (row (block bs b) l).wt 0) (block bs b).rows.length) bs.length

structure Segment where
  a : Nat
  b : Nat
  x : Nat
  y : Nat

def pieces (n k h : Nat) : List Segment :=
  (List.range n).map fun i =>
    ⟨limb k 48 i, limb k 48 (i+1), limb h 48 i, limb h 48 (i+1)⟩

def Segment.area (s : Segment) : Nat :=
  (s.b-s.a)*(s.x*(2*s.a+s.b)+s.y*(s.a+2*s.b))

def moment (l : List Segment) : Nat := (l.map Segment.area).sum

end Stage7C
