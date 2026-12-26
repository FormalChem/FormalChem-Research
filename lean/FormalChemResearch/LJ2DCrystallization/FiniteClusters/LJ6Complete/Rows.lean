module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Candidate

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768

-- Upper triangle of the moment matrix in lexicographic edge order.
def point (X : Config 2 6) : List ℝ := [
    1*1, 1*(sqDist X 0 1), 1*(sqDist X 0 2), 1*(sqDist X 0 3), 1*(sqDist X 0 4),
    1*(sqDist X 0 5), 1*(sqDist X 1 2), 1*(sqDist X 1 3), 1*(sqDist X 1 4), 1*(sqDist X 1 5),
    1*(sqDist X 2 3), 1*(sqDist X 2 4), 1*(sqDist X 2 5), 1*(sqDist X 3 4), 1*(sqDist X 3 5),
    1*(sqDist X 4 5), (sqDist X 0 1)*(sqDist X 0 1), (sqDist X 0 1)*(sqDist X 0 2), (sqDist X 0 1)*(sqDist X 0 3), (sqDist X 0 1)*(sqDist X 0 4),
    (sqDist X 0 1)*(sqDist X 0 5), (sqDist X 0 1)*(sqDist X 1 2), (sqDist X 0 1)*(sqDist X 1 3), (sqDist X 0 1)*(sqDist X 1 4), (sqDist X 0 1)*(sqDist X 1 5),
    (sqDist X 0 1)*(sqDist X 2 3), (sqDist X 0 1)*(sqDist X 2 4), (sqDist X 0 1)*(sqDist X 2 5), (sqDist X 0 1)*(sqDist X 3 4), (sqDist X 0 1)*(sqDist X 3 5),
    (sqDist X 0 1)*(sqDist X 4 5), (sqDist X 0 2)*(sqDist X 0 2), (sqDist X 0 2)*(sqDist X 0 3), (sqDist X 0 2)*(sqDist X 0 4), (sqDist X 0 2)*(sqDist X 0 5),
    (sqDist X 0 2)*(sqDist X 1 2), (sqDist X 0 2)*(sqDist X 1 3), (sqDist X 0 2)*(sqDist X 1 4), (sqDist X 0 2)*(sqDist X 1 5), (sqDist X 0 2)*(sqDist X 2 3),
    (sqDist X 0 2)*(sqDist X 2 4), (sqDist X 0 2)*(sqDist X 2 5), (sqDist X 0 2)*(sqDist X 3 4), (sqDist X 0 2)*(sqDist X 3 5), (sqDist X 0 2)*(sqDist X 4 5),
    (sqDist X 0 3)*(sqDist X 0 3), (sqDist X 0 3)*(sqDist X 0 4), (sqDist X 0 3)*(sqDist X 0 5), (sqDist X 0 3)*(sqDist X 1 2), (sqDist X 0 3)*(sqDist X 1 3),
    (sqDist X 0 3)*(sqDist X 1 4), (sqDist X 0 3)*(sqDist X 1 5), (sqDist X 0 3)*(sqDist X 2 3), (sqDist X 0 3)*(sqDist X 2 4), (sqDist X 0 3)*(sqDist X 2 5),
    (sqDist X 0 3)*(sqDist X 3 4), (sqDist X 0 3)*(sqDist X 3 5), (sqDist X 0 3)*(sqDist X 4 5), (sqDist X 0 4)*(sqDist X 0 4), (sqDist X 0 4)*(sqDist X 0 5),
    (sqDist X 0 4)*(sqDist X 1 2), (sqDist X 0 4)*(sqDist X 1 3), (sqDist X 0 4)*(sqDist X 1 4), (sqDist X 0 4)*(sqDist X 1 5), (sqDist X 0 4)*(sqDist X 2 3),
    (sqDist X 0 4)*(sqDist X 2 4), (sqDist X 0 4)*(sqDist X 2 5), (sqDist X 0 4)*(sqDist X 3 4), (sqDist X 0 4)*(sqDist X 3 5), (sqDist X 0 4)*(sqDist X 4 5),
    (sqDist X 0 5)*(sqDist X 0 5), (sqDist X 0 5)*(sqDist X 1 2), (sqDist X 0 5)*(sqDist X 1 3), (sqDist X 0 5)*(sqDist X 1 4), (sqDist X 0 5)*(sqDist X 1 5),
    (sqDist X 0 5)*(sqDist X 2 3), (sqDist X 0 5)*(sqDist X 2 4), (sqDist X 0 5)*(sqDist X 2 5), (sqDist X 0 5)*(sqDist X 3 4), (sqDist X 0 5)*(sqDist X 3 5),
    (sqDist X 0 5)*(sqDist X 4 5), (sqDist X 1 2)*(sqDist X 1 2), (sqDist X 1 2)*(sqDist X 1 3), (sqDist X 1 2)*(sqDist X 1 4), (sqDist X 1 2)*(sqDist X 1 5),
    (sqDist X 1 2)*(sqDist X 2 3), (sqDist X 1 2)*(sqDist X 2 4), (sqDist X 1 2)*(sqDist X 2 5), (sqDist X 1 2)*(sqDist X 3 4), (sqDist X 1 2)*(sqDist X 3 5),
    (sqDist X 1 2)*(sqDist X 4 5), (sqDist X 1 3)*(sqDist X 1 3), (sqDist X 1 3)*(sqDist X 1 4), (sqDist X 1 3)*(sqDist X 1 5), (sqDist X 1 3)*(sqDist X 2 3),
    (sqDist X 1 3)*(sqDist X 2 4), (sqDist X 1 3)*(sqDist X 2 5), (sqDist X 1 3)*(sqDist X 3 4), (sqDist X 1 3)*(sqDist X 3 5), (sqDist X 1 3)*(sqDist X 4 5),
    (sqDist X 1 4)*(sqDist X 1 4), (sqDist X 1 4)*(sqDist X 1 5), (sqDist X 1 4)*(sqDist X 2 3), (sqDist X 1 4)*(sqDist X 2 4), (sqDist X 1 4)*(sqDist X 2 5),
    (sqDist X 1 4)*(sqDist X 3 4), (sqDist X 1 4)*(sqDist X 3 5), (sqDist X 1 4)*(sqDist X 4 5), (sqDist X 1 5)*(sqDist X 1 5), (sqDist X 1 5)*(sqDist X 2 3),
    (sqDist X 1 5)*(sqDist X 2 4), (sqDist X 1 5)*(sqDist X 2 5), (sqDist X 1 5)*(sqDist X 3 4), (sqDist X 1 5)*(sqDist X 3 5), (sqDist X 1 5)*(sqDist X 4 5),
    (sqDist X 2 3)*(sqDist X 2 3), (sqDist X 2 3)*(sqDist X 2 4), (sqDist X 2 3)*(sqDist X 2 5), (sqDist X 2 3)*(sqDist X 3 4), (sqDist X 2 3)*(sqDist X 3 5),
    (sqDist X 2 3)*(sqDist X 4 5), (sqDist X 2 4)*(sqDist X 2 4), (sqDist X 2 4)*(sqDist X 2 5), (sqDist X 2 4)*(sqDist X 3 4), (sqDist X 2 4)*(sqDist X 3 5),
    (sqDist X 2 4)*(sqDist X 4 5), (sqDist X 2 5)*(sqDist X 2 5), (sqDist X 2 5)*(sqDist X 3 4), (sqDist X 2 5)*(sqDist X 3 5), (sqDist X 2 5)*(sqDist X 4 5),
    (sqDist X 3 4)*(sqDist X 3 4), (sqDist X 3 4)*(sqDist X 3 5), (sqDist X 3 4)*(sqDist X 4 5), (sqDist X 3 5)*(sqDist X 3 5), (sqDist X 3 5)*(sqDist X 4 5),
    (sqDist X 4 5)*(sqDist X 4 5)]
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
  v11 : ℤ
  v12 : ℤ
  v13 : ℤ
  v14 : ℤ
  v15 : ℤ

def eval (X : Config 2 6) (u : Form) : ℝ :=
  u.v0*1 + u.v1*(sqDist X 0 1) + u.v2*(sqDist X 0 2) + u.v3*(sqDist X 0 3) + u.v4*(sqDist X 0 4) + u.v5*(sqDist X 0 5) + u.v6*(sqDist X 1 2) + u.v7*(sqDist X 1 3) + u.v8*(sqDist X 1 4) + u.v9*(sqDist X 1 5) + u.v10*(sqDist X 2 3) + u.v11*(sqDist X 2 4) + u.v12*(sqDist X 2 5) + u.v13*(sqDist X 3 4) + u.v14*(sqDist X 3 5) + u.v15*(sqDist X 4 5)
def prod (u v : Form) : Row := [
    u.v0*v.v0, u.v0*v.v1+u.v1*v.v0, u.v0*v.v2+u.v2*v.v0, u.v0*v.v3+u.v3*v.v0, u.v0*v.v4+u.v4*v.v0,
    u.v0*v.v5+u.v5*v.v0, u.v0*v.v6+u.v6*v.v0, u.v0*v.v7+u.v7*v.v0, u.v0*v.v8+u.v8*v.v0, u.v0*v.v9+u.v9*v.v0,
    u.v0*v.v10+u.v10*v.v0, u.v0*v.v11+u.v11*v.v0, u.v0*v.v12+u.v12*v.v0, u.v0*v.v13+u.v13*v.v0, u.v0*v.v14+u.v14*v.v0,
    u.v0*v.v15+u.v15*v.v0, u.v1*v.v1, u.v1*v.v2+u.v2*v.v1, u.v1*v.v3+u.v3*v.v1, u.v1*v.v4+u.v4*v.v1,
    u.v1*v.v5+u.v5*v.v1, u.v1*v.v6+u.v6*v.v1, u.v1*v.v7+u.v7*v.v1, u.v1*v.v8+u.v8*v.v1, u.v1*v.v9+u.v9*v.v1,
    u.v1*v.v10+u.v10*v.v1, u.v1*v.v11+u.v11*v.v1, u.v1*v.v12+u.v12*v.v1, u.v1*v.v13+u.v13*v.v1, u.v1*v.v14+u.v14*v.v1,
    u.v1*v.v15+u.v15*v.v1, u.v2*v.v2, u.v2*v.v3+u.v3*v.v2, u.v2*v.v4+u.v4*v.v2, u.v2*v.v5+u.v5*v.v2,
    u.v2*v.v6+u.v6*v.v2, u.v2*v.v7+u.v7*v.v2, u.v2*v.v8+u.v8*v.v2, u.v2*v.v9+u.v9*v.v2, u.v2*v.v10+u.v10*v.v2,
    u.v2*v.v11+u.v11*v.v2, u.v2*v.v12+u.v12*v.v2, u.v2*v.v13+u.v13*v.v2, u.v2*v.v14+u.v14*v.v2, u.v2*v.v15+u.v15*v.v2,
    u.v3*v.v3, u.v3*v.v4+u.v4*v.v3, u.v3*v.v5+u.v5*v.v3, u.v3*v.v6+u.v6*v.v3, u.v3*v.v7+u.v7*v.v3,
    u.v3*v.v8+u.v8*v.v3, u.v3*v.v9+u.v9*v.v3, u.v3*v.v10+u.v10*v.v3, u.v3*v.v11+u.v11*v.v3, u.v3*v.v12+u.v12*v.v3,
    u.v3*v.v13+u.v13*v.v3, u.v3*v.v14+u.v14*v.v3, u.v3*v.v15+u.v15*v.v3, u.v4*v.v4, u.v4*v.v5+u.v5*v.v4,
    u.v4*v.v6+u.v6*v.v4, u.v4*v.v7+u.v7*v.v4, u.v4*v.v8+u.v8*v.v4, u.v4*v.v9+u.v9*v.v4, u.v4*v.v10+u.v10*v.v4,
    u.v4*v.v11+u.v11*v.v4, u.v4*v.v12+u.v12*v.v4, u.v4*v.v13+u.v13*v.v4, u.v4*v.v14+u.v14*v.v4, u.v4*v.v15+u.v15*v.v4,
    u.v5*v.v5, u.v5*v.v6+u.v6*v.v5, u.v5*v.v7+u.v7*v.v5, u.v5*v.v8+u.v8*v.v5, u.v5*v.v9+u.v9*v.v5,
    u.v5*v.v10+u.v10*v.v5, u.v5*v.v11+u.v11*v.v5, u.v5*v.v12+u.v12*v.v5, u.v5*v.v13+u.v13*v.v5, u.v5*v.v14+u.v14*v.v5,
    u.v5*v.v15+u.v15*v.v5, u.v6*v.v6, u.v6*v.v7+u.v7*v.v6, u.v6*v.v8+u.v8*v.v6, u.v6*v.v9+u.v9*v.v6,
    u.v6*v.v10+u.v10*v.v6, u.v6*v.v11+u.v11*v.v6, u.v6*v.v12+u.v12*v.v6, u.v6*v.v13+u.v13*v.v6, u.v6*v.v14+u.v14*v.v6,
    u.v6*v.v15+u.v15*v.v6, u.v7*v.v7, u.v7*v.v8+u.v8*v.v7, u.v7*v.v9+u.v9*v.v7, u.v7*v.v10+u.v10*v.v7,
    u.v7*v.v11+u.v11*v.v7, u.v7*v.v12+u.v12*v.v7, u.v7*v.v13+u.v13*v.v7, u.v7*v.v14+u.v14*v.v7, u.v7*v.v15+u.v15*v.v7,
    u.v8*v.v8, u.v8*v.v9+u.v9*v.v8, u.v8*v.v10+u.v10*v.v8, u.v8*v.v11+u.v11*v.v8, u.v8*v.v12+u.v12*v.v8,
    u.v8*v.v13+u.v13*v.v8, u.v8*v.v14+u.v14*v.v8, u.v8*v.v15+u.v15*v.v8, u.v9*v.v9, u.v9*v.v10+u.v10*v.v9,
    u.v9*v.v11+u.v11*v.v9, u.v9*v.v12+u.v12*v.v9, u.v9*v.v13+u.v13*v.v9, u.v9*v.v14+u.v14*v.v9, u.v9*v.v15+u.v15*v.v9,
    u.v10*v.v10, u.v10*v.v11+u.v11*v.v10, u.v10*v.v12+u.v12*v.v10, u.v10*v.v13+u.v13*v.v10, u.v10*v.v14+u.v14*v.v10,
    u.v10*v.v15+u.v15*v.v10, u.v11*v.v11, u.v11*v.v12+u.v12*v.v11, u.v11*v.v13+u.v13*v.v11, u.v11*v.v14+u.v14*v.v11,
    u.v11*v.v15+u.v15*v.v11, u.v12*v.v12, u.v12*v.v13+u.v13*v.v12, u.v12*v.v14+u.v14*v.v12, u.v12*v.v15+u.v15*v.v12,
    u.v13*v.v13, u.v13*v.v14+u.v14*v.v13, u.v13*v.v15+u.v15*v.v13, u.v14*v.v14, u.v14*v.v15+u.v15*v.v14,
    u.v15*v.v15]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Rows_product (X : Config 2 6) (u v : Form) :
    dot (prod u v) (point X) = eval X u * eval X v := by
  simp only [dot,prod,point,eval]
  push_cast
  ring

theorem square (X : Config 2 6) (u : Form) : Valid (point X) (prod u u) := by
  unfold Valid
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Rows_product]
  exact mul_self_nonneg _

theorem positive {X : Config 2 6} {u v : Form} (h : 0 ≤ eval X u) (g : 0 ≤ eval X v) :
    Valid (point X) (prod u v) := by
  unfold Valid
  rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Rows_product]
  exact mul_nonneg h g

end
end MorseAnd2DLJ.Six.Replay
