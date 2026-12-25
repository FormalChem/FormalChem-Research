module

public import FormalChemResearch.EnzymeCRNT.Horner

@[expose] public section
namespace FormalChemResearch.EnzymeCRNT.Certificate
open Tree

structure Side where
  a : Tree
  e : Tree
  u : Tree
  w : Tree
  g : Tree
  v : Tree

def Side.ell (s : Side) := s.a+s.e+s.u+s.w
def Side.A (s : Side) := s.ell+s.v+s.g
def Side.B (s : Side) := s.a*s.w+s.v*s.ell+s.g*(s.a+s.u+s.w)
def Side.C (s : Side) := (s.v+s.g)*s.a*s.w
def Side.E (s : Side) := (s.a+s.e)*s.w
def Side.F (s : Side) := s.a*s.w
def Side.T (s : Side) := s.v*s.ell+s.g*(s.u+s.w)

def left : Side := ⟨X 0,X 4,X 8,X 9,X 5,X 10+X 11⟩
def right : Side := ⟨X 3,X 6,X 12,X 13,X 7,X 14+X 15⟩

def c₁ := left.A + right.A + X 1 + X 2
def c₂ := left.B + right.B + left.A*right.A + X 1*(left.ell+right.A) +
  X 2*(right.ell+left.A) + X 1*X 11 + X 2*X 15
def c₃ := left.C+right.C+left.B*right.A+left.A*right.B+
  X 1*(left.E+left.ell*right.A+right.B)+X 2*(right.E+right.ell*left.A+left.B)+
  X 1*X 11*(left.ell+right.A)+X 2*X 15*(right.ell+left.A)
def c₄ := left.C*right.A+left.A*right.C+left.B*right.B+
  X 1*(left.E*right.A+left.ell*right.B+right.C)+X 2*(right.E*left.A+right.ell*left.B+left.C)+
  X 1*X 11*(left.F+left.ell*right.A+right.T)+X 2*X 15*(right.F+right.ell*left.A+left.T)

def gap := c₃ * (c₁*c₂-c₃) - (c₁*c₁)*c₄
