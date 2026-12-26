module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Witness
public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8RigidityUniqueness

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
open LJ8RigidityUniqueness (frobSq rigidSlice)
namespace Pure3DLJ7
noncomputable section

def diagonals : Finset (Fin 7 × Fin 7) := {(0,3),(0,4),(1,2),(1,4),(2,3)}

def moment (D : Config 7) (a b : Fin 3) :=
  ∑ i, (D i a * witness i b - D i b * witness i a)

/-- The linear slice removes translations and infinitesimal rotations. -/
def constraints : Config 7 →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun D := ![∑ i, D i 0, ∑ i, D i 1, ∑ i, D i 2,
    moment D 1 2, moment D 2 0, moment D 0 1]
  map_add' D E := by
    funext j
    fin_cases j <;> simp [moment,add_mul,sum_add_distrib,sum_sub_distrib] <;> ring
  map_smul' t D := by
    funext j
    fin_cases j <;> simp [moment,mul_assoc,mul_sum,mul_sub]

theorem slice_iff (D : Config 7) : D ∈ LinearMap.ker constraints ↔ rigidSlice witness D := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · intro k
      fin_cases k
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
    · funext k
      fin_cases k
      · simpa [cross_apply,Finset.sum_apply,constraints,moment] using congrFun h 3
      · simpa [cross_apply,Finset.sum_apply,constraints,moment] using congrFun h 4
      · simpa [cross_apply,Finset.sum_apply,constraints,moment] using congrFun h 5
  · rintro ⟨h,t⟩
    funext k
    fin_cases k
    · exact h 0
    · exact h 1
    · exact h 2
    · simpa [cross_apply,Finset.sum_apply,constraints,moment] using congrFun t 0
    · simpa [cross_apply,Finset.sum_apply,constraints,moment] using congrFun t 1
    · simpa [cross_apply,Finset.sum_apply,constraints,moment] using congrFun t 2

set_option maxHeartbeats 3000000 in
theorem slice_dimension : Module.finrank ℝ (LinearMap.ker constraints) = 15 := by
  have onto : Function.Surjective constraints := by
    intro y
    let t := -y 5 / (85188298/100000000)
    let u := (y 0 - y 4 / (51126020/100000000))/2
    let v := (y 1 - t + y 3 / (51126020/100000000))/2
    refine ⟨![![0,t,0],0,0,0,0,![u,v,y 2],![y 0-u,y 1-t-v,0]], ?_⟩
    funext i
    fin_cases i <;> norm_num [constraints,moment,witness,Fin.sum_univ_succ,t,u,v] <;> ring
  have h := LinearMap.finrank_range_add_finrank_ker constraints
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at h
  have ha : Module.finrank ℝ (Config 7) = 21 := by
    change Module.finrank ℝ (Matrix (Fin 7) (Fin 3) ℝ) = 21
    norm_num [Module.finrank_matrix]
  rw [ha] at h
  norm_num at h
  omega

def projection (X D : Config 7) (i j : Fin 7) :=
  ∑ k, (X i k-X j k)*(D i k-D j k)

def stiffness (D : Config 7) (p : Fin 7 × Fin 7) :=
  if p ∈ diagonals then -2 * projection witness D p.1 p.2 ^ 2
  else 14 * projection witness D p.1 p.2 ^ 2 - sqDist D p.1 p.2 / 2

end
end Pure3DLJ7
