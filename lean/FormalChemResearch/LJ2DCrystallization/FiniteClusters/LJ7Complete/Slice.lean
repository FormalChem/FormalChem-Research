module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness Matrix
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 2000000

/-- Two translations and the skew part of the cross Gram matrix. -/
def constraints : Points 2 7 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun D := ![∑ i, D i 0, ∑ i, D i 1,
    (∑ i, D i 1 * hexagon i 0) - ∑ i, D i 0 * hexagon i 1]
  map_add' D E := by
    funext i
    fin_cases i <;> simp [add_mul, Finset.sum_add_distrib]
    ring
  map_smul' t D := by
    funext i
    fin_cases i <;> simp [mul_assoc, Finset.mul_sum, mul_sub]

theorem slice_iff (D : Points 2 7) :
    D ∈ LinearMap.ker constraints ↔ rigidSlice hexagon D := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have r := sub_eq_zero.mp (show (∑ i, D i 1 * hexagon i 0) -
        (∑ i, D i 0 * hexagon i 1) = 0 from congrFun h 2)
    constructor
    · intro j
      fin_cases j
      · exact congrFun h 0
      · exact congrFun h 1
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact r | exact r.symm
  · intro h
    have r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h.2
    funext i
    fin_cases i
    · exact h.1 0
    · exact h.1 1
    · exact sub_eq_zero.mpr r

theorem slice_dimension : Module.finrank ℝ (LinearMap.ker constraints) = 11 := by
  have onto : Function.Surjective constraints := by
    intro y
    let t := y 2 / Real.sqrt radiusSq
    refine ⟨Matrix.of ![![0,t],![0,0],![0,0],![0,0],![0,0],![0,0],![y 0,y 1-t]],?_⟩
    have e : t * Real.sqrt radiusSq = y 2 :=
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr radius_pos).ne'
    funext i
    fin_cases i <;> norm_num [constraints,hexagon,Fin.sum_univ_succ,e]
  have h := LinearMap.finrank_range_add_finrank_ker constraints
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at h
  norm_num [Points,Module.finrank_matrix] at h
  omega

end
end MorseAnd2DLJ.Seven
