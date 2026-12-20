import BoundarySparseData
namespace RefinedBMV.AllNCubic
open SparseTerm
def stepTerm (x : SparseTerm) := {x with pow.step := x.pow.step + 1}

def diffTerms (c : Int) (r u E : Nat) : Nat → List SparseTerm
  | 0 => [⟨⟨r,u,0,E⟩,c⟩]
  | d+1 =>
    let prev := diffTerms c r u E d
    canonical (prev ++ scaled (-1) (prev.map stepTerm))

def expandRate (x : SparseTerm) :=
  diffTerms x.coeff x.pow.rate x.pow.step (x.pow.gap-x.pow.eps) x.pow.gap

def expandedRates (xs : List SparseTerm) := canonical (xs.flatMap expandRate)

theorem expand_no_gap (t : SparseTerm) (h : t.pow.gap = 0) :
    expandRate t = [⟨⟨t.pow.rate,t.pow.step,0,0⟩,t.coeff⟩] := by simp [expandRate,h,diffTerms]

end RefinedBMV.AllNCubic
