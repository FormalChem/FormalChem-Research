module

public import FormalChemResearch.EnzymeCRNT.GapData

@[expose] public section
namespace FormalChemResearch.EnzymeCRNT.Certificate
open Tree

def p₅ := left.C*right.B+left.B*right.C+
  X 1*(left.E*right.B+left.ell*right.C)+X 2*(right.E*left.B+right.ell*left.C)+
  X 1*X 11*(left.F*right.A+left.ell*right.T)+X 2*X 15*(right.F*left.A+right.ell*left.T)
def p₆ := left.C*right.C + X 1*left.E*right.C + X 2*right.E*left.C +
  X 1*X 11*left.F*right.T + X 2*X 15*right.F*left.T
def n₆ := X 11*X 15*(left.ell*X 1*X 3*X 7 + right.ell*X 0*X 2*X 5 + X 0*X 3*X 5*X 7)

def multiplier :=
  let l := X 4+X 8+X 9
  let m := X 6+X 12+X 13
  l*l*l*(X 3+X 7+X 14+X 15+m)+m*m*m*(X 0+X 5+X 10+X 11+l)+
    num 2*X 4*X 4*m*m+num 2*X 6*X 6*(X 8+X 9)*(l+X 4)+
    X 2*X 4*X 4*X 4+X 1*X 6*X 6*X 6

def band :=
  let delta := c₁*c₂-c₃
  let loss := c₁*c₄-p₅
  c₄*(c₃*delta) - p₅*(c₂*delta) - loss*loss + multiplier*(p₆-num 6*n₆)
