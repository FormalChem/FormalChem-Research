import Std

namespace RefinedBMV.Phase7H

structure Format where
  stride : Nat
  height : Nat
  width : Nat

def Format.base (f : Format) := 2 ^ (f.width + 1)
def Format.count (f : Format) := f.stride * f.height

structure Exponents where
  x : Nat
  y : Nat

def Exponents.key (d : Exponents) (s : Nat) := d.x + s*d.y
def Exponents.plus (d e : Exponents) : Exponents := ⟨d.x+e.x,d.y+e.y⟩
def Exponents.maxima (d e : Exponents) : Exponents := ⟨max d.x e.x,max d.y e.y⟩

def Format.ones (f : Format) := (f.base ^ f.count - 1) / (f.base - 1)

structure Word where
  d : Exponents
  mass : Nat
  raw : Int

def Word.add (a b : Word) : Word := ⟨a.d.maxima b.d, a.mass+b.mass, a.raw+b.raw⟩
def Word.neg (a : Word) : Word := ⟨a.d, a.mass, -a.raw⟩
def Word.mul (a b : Word) : Word := ⟨a.d.plus b.d, a.mass*b.mass, a.raw*b.raw⟩
def Word.lit (n : Nat) : Word := ⟨⟨0,0⟩,n,n⟩
def Word.pow (a : Word) : Nat → Word
  | 0 => .lit 1
  | n+1 => (a.pow n).mul a

inductive Form
  | zero
  | lit (n : Nat)
  | X
  | Y
  | add (a b : Form)
  | neg (a : Form)
  | mul (a b : Form)
  | pow (a : Form) (n : Nat)
  | times (n : Nat) (a : Form)

instance (i : Nat) : OfNat Form i := ⟨Form.lit i⟩
instance : Add Form := ⟨Form.add⟩
instance : Mul Form := ⟨Form.mul⟩
instance : Sub Form := ⟨fun a b => a.add b.neg⟩
instance : Pow Form Nat := ⟨Form.pow⟩

def Form.run (f : Format) : Form → Word
  | .zero => .lit 0
  | .lit n => .lit n
  | .X => ⟨⟨1,0⟩,1,f.base⟩
  | .Y => ⟨⟨0,1⟩,1,(f.base : Int)^f.stride⟩
  | .add a b => (a.run f).add (b.run f)
  | .neg a => (a.run f).neg
  | .mul a b => (a.run f).mul (b.run f)
  | .pow a n => (a.run f).pow n
  | .times n a => (Word.lit n).mul (a.run f)

def Form.check (f : Format) (a : Form) : Bool :=
  let u := a.run f
  u.d.x < f.stride && u.d.y < f.height && 2*u.mass < f.base &&
    0 ≤ u.raw && (u.raw.toNat &&& ((2^f.width-1)*f.ones)) == u.raw.toNat

structure Six (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α

def Six.map {α β} (p : α → β) (u : Six α) : Six β :=
  ⟨p u.a, p u.b, p u.c, p u.d, p u.e, p u.f⟩

abbrev Bin := Six Form
abbrev Grid := Six Bin

def high (u : Bin) : Bin :=
  ⟨(.add (.add (.add (.add (.add u.a u.b) u.c) u.d) u.e) u.f),
   (.add (.add (.add (.add u.b (.times 2 u.c)) (.times 3 u.d)) (.times 4 u.e)) (.times 5 u.f)),
   (.add (.add (.add u.c (.times 3 u.d)) (.times 6 u.e)) (.times 10 u.f)),
   (.add (.add u.d (.times 4 u.e)) (.times 10 u.f)),
   (.add u.e (.times 5 u.f)),
   u.f⟩

def low (u : Bin) : Bin :=
  ⟨u.a,
   (.add (.times 5 u.a) u.b),
   (.add (.add (.times 10 u.a) (.times 4 u.b)) u.c),
   (.add (.add (.add (.times 10 u.a) (.times 6 u.b)) (.times 3 u.c)) u.d),
   (.add (.add (.add (.add (.times 5 u.a) (.times 4 u.b)) (.times 3 u.c)) (.times 2 u.d)) u.e),
   (.add (.add (.add (.add (.add u.a u.b) u.c) u.d) u.e) u.f)⟩

def scaled (u : Bin) (a b : Nat) : Bin :=
  ⟨.times (a^0*b^5) u.a,
   .times (a^1*b^4) u.b,
   .times (a^2*b^3) u.c,
   .times (a^3*b^2) u.d,
   .times (a^4*b^1) u.e,
   .times (a^5*b^0) u.f⟩

inductive Tree
  | leaf
  | fork (hi lo : Tree)

def bp (f : Format) : Tree → Bin → Bool
  | .leaf, u => u.a.check f &&
      u.b.check f &&
      u.c.check f &&
      u.d.check f &&
      u.e.check f &&
      u.f.check f
  | .fork r l, u => bp f r (high u) && bp f l (low u)

inductive Hint
  | direct
  | split (a b : Nat) (t : Tree)

def checkBin (f : Format) (u : Bin) : Hint → Bool
  | .direct => bp f .leaf u
  | .split a b t => Nat.ble 1 a && Nat.ble 1 b && bp f t (scaled u a b)

def transpose (g : Grid) : Grid :=
  ⟨⟨g.a.a, g.b.a, g.c.a, g.d.a, g.e.a, g.f.a⟩,
   ⟨g.a.b, g.b.b, g.c.b, g.d.b, g.e.b, g.f.b⟩,
   ⟨g.a.c, g.b.c, g.c.c, g.d.c, g.e.c, g.f.c⟩,
   ⟨g.a.d, g.b.d, g.c.d, g.d.d, g.e.d, g.f.d⟩,
   ⟨g.a.e, g.b.e, g.c.e, g.d.e, g.e.e, g.f.e⟩,
   ⟨g.a.f, g.b.f, g.c.f, g.d.f, g.e.f, g.f.f⟩⟩

def block (f : Format) (g : Grid) (h : Six Hint) : Bool :=
  checkBin f g.a h.a &&
  checkBin f g.b h.b &&
  checkBin f g.c h.c &&
  checkBin f g.d h.d &&
  checkBin f g.e h.e &&
  checkBin f g.f h.f

inductive Patch
  | leaf (t : Six Hint)
  | fork (hi lo : Patch)

def patches (f : Format) : Patch → Grid → Bool
  | .leaf t, g => block f (transpose g) t
  | .fork r l, g => patches f r (g.map high) && patches f l (g.map low)

inductive Factor
  | sum
  | right
  | left

/-- Coefficients of Q(S·factor(v,w),v,w), indexed by S and v. -/
def liftGrid (g : Grid) : Factor → Grid
  | .sum =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨g.b.a, (.add g.b.a g.b.b), (.add g.b.b g.b.c), (.add g.b.c g.b.d), (.add g.b.d g.b.e), g.b.e⟩,
     ⟨g.c.a, (.add (.times 2 g.c.a) g.c.b), (.add (.add g.c.a (.times 2 g.c.b)) g.c.c), (.add (.add g.c.b (.times 2 g.c.c)) g.c.d), (.add g.c.c (.times 2 g.c.d)), g.c.d⟩,
     ⟨g.d.a, (.add (.times 3 g.d.a) g.d.b), (.add (.add (.times 3 g.d.a) (.times 3 g.d.b)) g.d.c), (.add (.add g.d.a (.times 3 g.d.b)) (.times 3 g.d.c)), (.add g.d.b (.times 3 g.d.c)), g.d.c⟩,
     ⟨g.e.a, (.add (.times 4 g.e.a) g.e.b), (.add (.times 6 g.e.a) (.times 4 g.e.b)), (.add (.times 4 g.e.a) (.times 6 g.e.b)), (.add g.e.a (.times 4 g.e.b)), g.e.b⟩,
     ⟨g.f.a, (.times 5 g.f.a), (.times 10 g.f.a), (.times 10 g.f.a), (.times 5 g.f.a), g.f.a⟩⟩
  | .right =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨g.b.a, g.b.b, g.b.c, g.b.d, g.b.e, .zero⟩,
     ⟨g.c.a, g.c.b, g.c.c, g.c.d, .zero, .zero⟩,
     ⟨g.d.a, g.d.b, g.d.c, .zero, .zero, .zero⟩,
     ⟨g.e.a, g.e.b, .zero, .zero, .zero, .zero⟩,
     ⟨g.f.a, .zero, .zero, .zero, .zero, .zero⟩⟩
  | .left =>
    ⟨⟨g.a.a, g.a.b, g.a.c, g.a.d, g.a.e, g.a.f⟩,
     ⟨.zero, g.b.a, g.b.b, g.b.c, g.b.d, g.b.e⟩,
     ⟨.zero, .zero, g.c.a, g.c.b, g.c.c, g.c.d⟩,
     ⟨.zero, .zero, .zero, g.d.a, g.d.b, g.d.c⟩,
     ⟨.zero, .zero, .zero, .zero, g.e.a, g.e.b⟩,
     ⟨.zero, .zero, .zero, .zero, .zero, g.f.a⟩⟩

inductive Program
  | binary (h : Six Hint)
  | patch (u : Factor) (t : Patch)

def checkSlot (f : Format) (g : Grid) : Program → Bool
  | .binary h => block f (liftGrid g .right) h
  | .patch u t => patches f t (liftGrid g u)

inductive Chart
  | first | second | c102 | c120 | c201 | c210 | c021
  deriving DecidableEq

structure Payload where
  w014 : Form
  w023 : Form
  w032 : Form
  w041 : Form
  w104 : Form
  w113 : Form
  w122 : Form
  w131 : Form
  w140 : Form
  w203 : Form
  w212 : Form
  w221 : Form
  w230 : Form
  w302 : Form
  w311 : Form
  w320 : Form
  w401 : Form
  w410 : Form

def convolve (a : Form) (p : Nat → Form) : Nat → Form
  | 0 => .lit 1
  | n+1 => .add (p (n+1)) (.mul a (convolve a p n))

def complete : List Form → Nat → Form
  | [] => fun n => if n = 0 then .lit 1 else .zero
  | a :: l => convolve a (complete l)

def chooseCoeff : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseCoeff n k + chooseCoeff n (k + 1)

def kernelForm (n : Nat) (a b c d e : Form) : Form :=
  .add (complete [a^5,b^5,c^5,d^5,e^5] n)
    (.neg (.times (chooseCoeff (n+4) 4) ((a*b*c*d*e)^n)))

def directWeights (n : Nat) (r s : Form) : Payload :=
  ⟨kernelForm n r (r*s) (r*s) (r*s) (r*s),
   kernelForm n r r (r*s) (r*s) (r*s),
   kernelForm n r r r (r*s) (r*s),
   kernelForm n r r r r (r*s),
   kernelForm n (.lit 1) (r*s) (r*s) (r*s) (r*s),
   kernelForm n (.lit 1) r (r*s) (r*s) (r*s),
   kernelForm n (.lit 1) r r (r*s) (r*s),
   kernelForm n (.lit 1) r r r (r*s),
   kernelForm n (.lit 1) r r r r,
   kernelForm n (.lit 1) (.lit 1) (r*s) (r*s) (r*s),
   kernelForm n (.lit 1) (.lit 1) r (r*s) (r*s),
   kernelForm n (.lit 1) (.lit 1) r r (r*s),
   kernelForm n (.lit 1) (.lit 1) r r r,
   kernelForm n (.lit 1) (.lit 1) (.lit 1) (r*s) (r*s),
   kernelForm n (.lit 1) (.lit 1) (.lit 1) r (r*s),
   kernelForm n (.lit 1) (.lit 1) (.lit 1) r r,
   kernelForm n (.lit 1) (.lit 1) (.lit 1) (.lit 1) (r*s),
   kernelForm n (.lit 1) (.lit 1) (.lit 1) (.lit 1) r⟩

def rootsX : Form := Form.X.add (.lit 1)
def rootsY : Form := Form.Y.add (.lit 1)
def finiteWeights (n : Nat) := directWeights n rootsX rootsY

def scales (n : Nat) (r s : Form) : Chart → Form × Form × Form
  | .first | .second =>
    ((r^5-1)*(.lit n : Form)*s^n, r^5*(s^5-1)*(.lit n : Form)*s^n, r^5*s^5)
  | .c102 => (r^5*(s^5-1)*s^n*Form.X, r^5*(s^5-1)*s^n*(Form.X+Form.Y),
      (r^5*s^5-1)*(Form.X+Form.Y))
  | .c120 => (r^5*(s^5-1),r^5-1,r^5-1)
  | _ => (1,1,1)

def gapScales (n : Nat) := scales n rootsX rootsY

def Accept (n : Nat) (q : Chart) (g : Payload → Form × Form × Form → Grid) : Prop :=
  ∃ f p, checkSlot f (g (finiteWeights n) (gapScales n q)) p = true

end RefinedBMV.Phase7H
