module

public import FormalChemResearch.CatalysisHopfERK.Orientation

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Slope
open Matrix

def mid (x y : State) : State := fun i => (x i+y i)/2
def step (x y : State) : Vec := ![y 3-x 3,y 4-x 4,y 5-x 5,y 6-x 6,y 7-x 7,
  y 8-x 8,y 9-x 9,y 10-x 10,y 11-x 11]

variable {k : Rates (Fin 18)} {x y : State}

theorem mid_pos (hx : IsPos x) (hy : IsPos y) : IsPos (mid x y) :=
  fun i => div_pos (add_pos (hx i) (hy i)) (by norm_num)

theorem step_eq (h : Balance k x) (g : Balance k y) (hs : (totals x).1 = (totals y).1)
    (hf : (totals x).2.2 = (totals y).2.2) (i : Nine) :
    colE k (mid x y) i () * ((totals y).2.1-(totals x).2.1) +
      (entries k (mid x y) *ᵥ step x y) i = 0 := by
  have a := (stationary_iff k x).mpr h
  have b := (stationary_iff k y).mpr g
  rw [velocityFull] at a b
  have c := congrFun a (Fin.ofNat 12 (i.val+3))
  have d := congrFun b (Fin.ofNat 12 (i.val+3))
  have h0 : y 0 = x 0 + x 3+x 4+x 5+x 6+x 7+x 8+x 9+x 10+x 11 -
      (y 3+y 4+y 5+y 6+y 7+y 8+y 9+y 10+y 11) := by simp [totals] at hs; linarith
  have h2 : y 2 = x 2+x 3+x 4+x 5-(y 3+y 4+y 5) := by simp [totals] at hf; linarith
  fin_cases i <;> norm_num [Fin.ofNat,step,colE,colV,entries,mulVec,dotProduct,
    Fin.sum_univ_succ,totals,mid,h0,h2] at c d ⊢ <;> linear_combination d-c

theorem secant (hx : IsPos x) (hy : IsPos y) (h : Balance k x) (g : Balance k y)
    (hs : (totals x).1 = (totals y).1) (hf : (totals x).2.2 = (totals y).2.2)
    {u v : ℝ} (hu : x 1 = u*x 2) (hv : y 1 = v*y 2) :
    orientation k (mid x y) * ((totals y).2.1-(totals x).2.1) =
    ((v-u)*(2*x 2*y 2/(x 2+y 2))) * (entries k (mid x y)).det := by
  unfold orientation
  rw [secant_det _ _ _ _ _ (step_eq h g hs hf)]
  congr 1
  have hh : 0 < x 2+y 2 := add_pos (hx 2) (hy 2)
  simp [totals] at hf
  have hy2 : y 3+y 4+y 5-(x 3+x 4+x 5) = x 2-y 2 := by linarith
  norm_num [row,mulVec,dotProduct,Fin.sum_univ_succ,step,totals,mid,hu,hv]
  field_simp
  linear_combination (u*x 2+v*y 2)*hy2

end Slope

end CatalysisHopfERK.ERK
