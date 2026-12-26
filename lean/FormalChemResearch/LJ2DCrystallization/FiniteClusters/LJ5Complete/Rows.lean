module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Five.Replay
open Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- The three trees use the N5 exclusion archive (Zenodo 10.5281/zenodo.25580806)
   for masks 0, 1 and 3. The splits are rounded to a grid of step 1/100000
   in squared distance. Both children include the cut. New dual witnesses
   allow some subtrees to terminate at their parent.

   Each leaf supplies a sum of squares, traceless tensor forms and products
   of nonnegative affine forms. Ten scalar inequalities, with a common virial
   multiplier and energy multiplier 10^22, give an upper bound of zero on
   the target row. The kernel checks the scalar Bernstein coefficients and
   the strict positivity of the residual using 0 ≤ qᵢ qⱼ ≤ 36. Neither the
   numerical solver nor the archive is needed to check these witnesses. -/

-- Rows use the upper triangle of (1,q)(1,q)ᵀ in lexicographic edge order.
def point (X : Config 2 5) : List ℝ :=
  [1*1, 1*(sqDist X 0 1), 1*(sqDist X 0 2), 1*(sqDist X 0 3), 1*(sqDist X 0 4), 1*(sqDist X 1 2), 1*(sqDist X 1 3), 1*(sqDist X 1 4), 1*(sqDist X 2 3), 1*(sqDist X 2 4), 1*(sqDist X 3 4), (sqDist X 0 1)*(sqDist X 0 1), (sqDist X 0 1)*(sqDist X 0 2), (sqDist X 0 1)*(sqDist X 0 3), (sqDist X 0 1)*(sqDist X 0 4), (sqDist X 0 1)*(sqDist X 1 2), (sqDist X 0 1)*(sqDist X 1 3), (sqDist X 0 1)*(sqDist X 1 4), (sqDist X 0 1)*(sqDist X 2 3), (sqDist X 0 1)*(sqDist X 2 4), (sqDist X 0 1)*(sqDist X 3 4), (sqDist X 0 2)*(sqDist X 0 2), (sqDist X 0 2)*(sqDist X 0 3), (sqDist X 0 2)*(sqDist X 0 4), (sqDist X 0 2)*(sqDist X 1 2), (sqDist X 0 2)*(sqDist X 1 3), (sqDist X 0 2)*(sqDist X 1 4), (sqDist X 0 2)*(sqDist X 2 3), (sqDist X 0 2)*(sqDist X 2 4), (sqDist X 0 2)*(sqDist X 3 4), (sqDist X 0 3)*(sqDist X 0 3), (sqDist X 0 3)*(sqDist X 0 4), (sqDist X 0 3)*(sqDist X 1 2), (sqDist X 0 3)*(sqDist X 1 3), (sqDist X 0 3)*(sqDist X 1 4), (sqDist X 0 3)*(sqDist X 2 3), (sqDist X 0 3)*(sqDist X 2 4), (sqDist X 0 3)*(sqDist X 3 4), (sqDist X 0 4)*(sqDist X 0 4), (sqDist X 0 4)*(sqDist X 1 2), (sqDist X 0 4)*(sqDist X 1 3), (sqDist X 0 4)*(sqDist X 1 4), (sqDist X 0 4)*(sqDist X 2 3), (sqDist X 0 4)*(sqDist X 2 4), (sqDist X 0 4)*(sqDist X 3 4), (sqDist X 1 2)*(sqDist X 1 2), (sqDist X 1 2)*(sqDist X 1 3), (sqDist X 1 2)*(sqDist X 1 4), (sqDist X 1 2)*(sqDist X 2 3), (sqDist X 1 2)*(sqDist X 2 4), (sqDist X 1 2)*(sqDist X 3 4), (sqDist X 1 3)*(sqDist X 1 3), (sqDist X 1 3)*(sqDist X 1 4), (sqDist X 1 3)*(sqDist X 2 3), (sqDist X 1 3)*(sqDist X 2 4), (sqDist X 1 3)*(sqDist X 3 4), (sqDist X 1 4)*(sqDist X 1 4), (sqDist X 1 4)*(sqDist X 2 3), (sqDist X 1 4)*(sqDist X 2 4), (sqDist X 1 4)*(sqDist X 3 4), (sqDist X 2 3)*(sqDist X 2 3), (sqDist X 2 3)*(sqDist X 2 4), (sqDist X 2 3)*(sqDist X 3 4), (sqDist X 2 4)*(sqDist X 2 4), (sqDist X 2 4)*(sqDist X 3 4), (sqDist X 3 4)*(sqDist X 3 4)]
structure Form where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  v9 : ℤ
  v10 : ℤ
def eval (X : Config 2 5) (u : Form) : ℝ :=
  u.v0*1 + u.v1*(sqDist X 0 1) + u.v2*(sqDist X 0 2) + u.v3*(sqDist X 0 3) + u.v4*(sqDist X 0 4) + u.v5*(sqDist X 1 2) + u.v6*(sqDist X 1 3) + u.v7*(sqDist X 1 4) + u.v8*(sqDist X 2 3) + u.v9*(sqDist X 2 4) + u.v10*(sqDist X 3 4)
def prod (u v : Form) : Row :=
  [u.v0*v.v0, u.v0*v.v1 + u.v1*v.v0, u.v0*v.v2 + u.v2*v.v0, u.v0*v.v3 + u.v3*v.v0, u.v0*v.v4 + u.v4*v.v0, u.v0*v.v5 + u.v5*v.v0, u.v0*v.v6 + u.v6*v.v0, u.v0*v.v7 + u.v7*v.v0, u.v0*v.v8 + u.v8*v.v0, u.v0*v.v9 + u.v9*v.v0, u.v0*v.v10 + u.v10*v.v0, u.v1*v.v1, u.v1*v.v2 + u.v2*v.v1, u.v1*v.v3 + u.v3*v.v1, u.v1*v.v4 + u.v4*v.v1, u.v1*v.v5 + u.v5*v.v1, u.v1*v.v6 + u.v6*v.v1, u.v1*v.v7 + u.v7*v.v1, u.v1*v.v8 + u.v8*v.v1, u.v1*v.v9 + u.v9*v.v1, u.v1*v.v10 + u.v10*v.v1, u.v2*v.v2, u.v2*v.v3 + u.v3*v.v2, u.v2*v.v4 + u.v4*v.v2, u.v2*v.v5 + u.v5*v.v2, u.v2*v.v6 + u.v6*v.v2, u.v2*v.v7 + u.v7*v.v2, u.v2*v.v8 + u.v8*v.v2, u.v2*v.v9 + u.v9*v.v2, u.v2*v.v10 + u.v10*v.v2, u.v3*v.v3, u.v3*v.v4 + u.v4*v.v3, u.v3*v.v5 + u.v5*v.v3, u.v3*v.v6 + u.v6*v.v3, u.v3*v.v7 + u.v7*v.v3, u.v3*v.v8 + u.v8*v.v3, u.v3*v.v9 + u.v9*v.v3, u.v3*v.v10 + u.v10*v.v3, u.v4*v.v4, u.v4*v.v5 + u.v5*v.v4, u.v4*v.v6 + u.v6*v.v4, u.v4*v.v7 + u.v7*v.v4, u.v4*v.v8 + u.v8*v.v4, u.v4*v.v9 + u.v9*v.v4, u.v4*v.v10 + u.v10*v.v4, u.v5*v.v5, u.v5*v.v6 + u.v6*v.v5, u.v5*v.v7 + u.v7*v.v5, u.v5*v.v8 + u.v8*v.v5, u.v5*v.v9 + u.v9*v.v5, u.v5*v.v10 + u.v10*v.v5, u.v6*v.v6, u.v6*v.v7 + u.v7*v.v6, u.v6*v.v8 + u.v8*v.v6, u.v6*v.v9 + u.v9*v.v6, u.v6*v.v10 + u.v10*v.v6, u.v7*v.v7, u.v7*v.v8 + u.v8*v.v7, u.v7*v.v9 + u.v9*v.v7, u.v7*v.v10 + u.v10*v.v7, u.v8*v.v8, u.v8*v.v9 + u.v9*v.v8, u.v8*v.v10 + u.v10*v.v8, u.v9*v.v9, u.v9*v.v10 + u.v10*v.v9, u.v10*v.v10]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Rows_product (X : Config 2 5) (u v : Form) :
    dot (prod u v) (point X) = eval X u * eval X v := by
  simp only [dot,prod,point,eval]
  push_cast
  ring

theorem square (X : Config 2 5) (u : Form) : Valid (point X) (prod u u) := by
  unfold Valid
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Rows_product]
  exact mul_self_nonneg _

theorem positive {X : Config 2 5} {u v : Form} (h : 0 ≤ eval X u) (g : 0 ≤ eval X v) :
    Valid (point X) (prod u v) := by
  unfold Valid
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Rows_product]
  exact mul_nonneg h g

end
end MorseAnd2DLJ.Five.Replay
