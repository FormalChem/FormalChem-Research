/- Mathlib-free integer tensor reconstruction for WP-5C.
M1IntBernstein checks the matrix dimensions. M1IntBernsteinReal proves
nonnegativity in the power basis from the checked reconstruction and
column positivity. M1IntSoundness.tensor_panel states the additional
analytic and polynomial identities needed for the original inequality. -/
namespace PerdewSunSchurPSD.M1IntCore

/-- Integer dot product of two coefficient lists. -/
def idot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a*b + idot as bs

def smul (c : Int) (v : List Int) : List Int := v.map (fun x => c*x)
def vadd : List Int → List Int → List Int := List.zipWith (fun x y => x+y)
def mv (T : List (List Int)) (v : List Int) : List Int := T.map (fun row => idot row v)

def combine (coeffs : List Int) (rows : List (List Int)) (w : Nat) : List Int :=
  (List.zipWith smul coeffs rows).foldl vadd (List.replicate w 0)

def mvMat (T : List (List Int)) (M : List (List Int)) (w : Nat) : List (List Int) :=
  T.map (fun crow => combine crow M w)

/-- Bernstein -> power reconstruction of a (d+1)x(d+1) integer tensor `b`
using the 1D Bernstein->power transform matrices `Tx`, `Ty`. -/
def recon (b Tx Ty : List (List Int)) (w : Nat) : List (List Int) :=
  mvMat Tx (b.map (fun row => mv Ty row)) w

/-- All Bernstein coefficients are nonnegative. -/
def allNonnegT (b : List (List Int)) : Bool := b.all (fun r => r.all (fun x => decide (0 ≤ x)))

/-- A positive Bernstein tensor with the specified power coefficients.
Use certified for the dimension-checked version. -/
def panelOK (b Tx Ty a : List (List Int)) (w : Nat) : Bool :=
  allNonnegT b && decide (recon b Tx Ty w = a)

/-- Self-test: a degree-2 panel with nonnegative Bernstein coeffs. The 1D
degree-2 Bernstein->power matrix is [[1,0,0],[-2,2,0],[1,-2,1]]. -/
def T2 : List (List Int) := [[1,0,0],[-2,2,0],[1,-2,1]]
def bSelf : List (List Int) := [[1,0,1],[0,0,0],[1,0,1]]
def aSelf : List (List Int) := recon bSelf T2 T2 3

theorem selftest_recon : aSelf = [[1,-2,2],[-2,4,-4],[2,-4,4]] := by decide +kernel
theorem selftest_panel : panelOK bSelf T2 T2 aSelf 3 = true := by decide +kernel

end PerdewSunSchurPSD.M1IntCore

#print axioms PerdewSunSchurPSD.M1IntCore.selftest_panel
