import Lean
import PackedSweep

namespace RefinedBMV.Phase5R5

def Strip.cell (width : ℕ) (y : Strip) (i : ℕ) : List ℤ :=
  unpack width 13 (y.payload / (2 ^ (width*13*i)) % (2 ^ (width*13)))

structure Slice where
  a : ℤ
  b : ℤ
  coeff : ℕ → List ℤ

def AffineSource.slices (s : AffineSource) : List Slice :=
  s.ys.map fun y => ⟨y.a,y.b,Strip.cell s.width y⟩

def Slice.advance (x y : Slice) : Slice :=
  ⟨y.a,y.b,fun i => adv (y.a-x.a) (y.b-x.b) (y.coeff i) 0⟩

def asColumn (xs : List Knot) (f : ℕ → List ℤ) : List Cell :=
  xs.zipIdx.map fun (x,i) => ⟨x.a,x.b,f i⟩

def project (xs : List Knot) (ys : List Slice) : List Cell :=
  asColumn xs (fun i => (ys.map (fun y => y.coeff i)).foldr zipAdd [])

def projections (xs : List Knot) : ℕ → List Slice → List (List Cell)
  | 0, _ => []
  | _+1, [] => []
  | k+1, y::ys => project xs (y::ys) :: projections xs k (ys.map (Slice.advance y))

def AffineSource.columns (s : AffineSource) :=
  projections s.xs s.ys.length s.slices

noncomputable def surface (xs : List Knot) (ys : List Slice) (M t u : ℝ) : ℝ :=
  (ys.map fun y => expSum M (asColumn xs y.coeff) t *
    Real.exp (((y.a:ℝ)*(M+1)+y.b)*u)).sum

noncomputable def AffineSource.value (s : AffineSource) := surface s.xs s.slices

end RefinedBMV.Phase5R5
