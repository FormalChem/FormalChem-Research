import SpectralCore
import TailSweep

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code

/-- The ten coefficients in the order variable are consecutive, followed
by the horizontal and vertical rate codes and finally the gap monomial. -/
def key (a : Index) :=
  a.n + 10*(a.b+18*a.x + 108*(a.c+14*a.y + 140*(a.v+6*a.s)))

def run (B : Nat) : Term → Packed
  | .lit n => .lit n
  | .var a => ⟨a,1,(B^key a:Nat),a.s+a.v ≤ a.deg⟩
  | .add a b => (run B a).add (run B b)
  | .neg a => (run B a).neg
  | .mul a b => (run B a).mul (run B b)
  | .pow a n => (run B a).pow n

abbrev Line := List (Nat × List Int)
abbrev Slice := List (Nat × Line)
abbrev Table := List (Nat × Slice)

def horner (n : Nat) : List Int → Int
  | [] => 0
  | c::cs => c + (n:Int)*horner n cs

def block (stride : Nat) {α : Type} (f : α → Int) (es : List (Nat × α)) :=
  (es.map fun p => f p.2 * ((Code.radix^(stride*p.1):Nat):Int)).sum

def encode := block 151200 (block 1080 (block 10 (horner radix)))

def weight (s : Table) :=
  (s.map fun m => (m.2.map fun y => (y.2.map fun x =>
    (x.2.map Int.natAbs).sum).sum).sum).sum

def small (s : Table) := s.all fun m =>
  m.1 / 6 + m.1 % 6 ≤ 5 && m.2.all fun y =>
    y.1 < 140 && y.2.all fun x => x.1 < 108 && x.2.length ≤ 10

def matchesRow (s : Table) (q : Chart) (k : RowId) :=
  let p := run radix (Symbolic.row q k)
  p.ok && p.d.small && small s && p.mass + weight s < radix && encode s == p.raw

def toRate (stride i : Nat) : Rate := (i/stride, 51*(i/stride) + 5*(i%stride))

def inputX (B : Nat) (s : Line) : Stream :=
  s.map fun p => (rate B (toRate 18 p.1), horner (B+51) p.2)

def bands (B : Nat) (xs : List Nat) (s : Slice) : List (Nat × List Int) :=
  s.map fun p => (rate B (toRate 14 p.1), project xs (inputX B p.2))

def column (a : List (Nat × List Int)) (i : Nat) : Stream :=
  a.map fun p => (p.1, p.2[i]?.getD 0)

end RefinedBMV.Phase7H.Newton.Sweep

namespace RefinedBMV.Phase7H.Newton.Sweep

def encSlice := block 1080 (block 10 (horner Code.radix))
def fragments (s : Table) := s.map fun p => (p.1, encSlice p.2)

def totalRaw := block 151200 (fun z : Int => z)

def coverX (B : Nat) (xs : List Nat) (s : Slice) : Bool :=
  s.all fun p => fits xs (inputX B p.2)

end RefinedBMV.Phase7H.Newton.Sweep
