import Init

namespace Stage8Universal.Core

def U : Nat := 10^9
def V : Nat := 10^36
def Q : Nat := 2^40
def B : Nat := 2^44
def gridScale : Nat := 16384

structure Factor where
  weight : Nat
  coeff : List Int

structure Piece where
  right : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat

def Piece.total (p : Piece) := p.c0 + p.c1 + p.c2 + p.c3 + p.c4 + p.c5

def Piece.floor (p : Piece) :=
  min p.c0 (min p.c1 (min p.c2 (min p.c3 (min p.c4 p.c5))))

def normNum : Nat → List Int → Nat
  | _, [] => 0
  | i, x :: xs => (i+1)*(i+2)*(i+3)*x.natAbs^2 + normNum (i+1) xs

def energy : List Factor → Nat
  | [] => 0
  | f :: fs => f.weight * normNum 0 f.coeff + energy fs

def mass : Nat → List Piece → Nat
  | _, [] => 0
  | a, p :: ps => (p.right - a) * p.total + mass p.right ps

def ordered (T m d : Nat) : Nat → List Piece → Bool
  | a, [] => a == T
  | a, p :: ps => decide (a < p.right) &&
      decide (2*m*V*U^3 ≤ p.floor*T^3*d) && ordered T m d p.right ps

def energyDen (weightDen : Nat) := 16 * 10^44 * weightDen
def massDen := 54 * U * V

end Stage8Universal.Core
