module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Energy

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

abbrev Slice := Fin 12 → ℝ

/-- Fix the midpoint of 01, keep 01 on the x-axis, and keep the direction
of 23 parallel to the xy-plane. -/
def velocity : Slice →ₗ[ℝ] Config 6 where
  toFun v := ![![v 0,0,0], ![-v 0,0,0], ![v 1,v 2,v 3], ![v 4,v 5,v 3],
    ![v 6,v 7,v 8], ![v 9,v 10,v 11]]
  map_add' v w := by
    funext i k
    fin_cases i <;> fin_cases k <;> simp [add_comm]
  map_smul' r v := by
    funext i k
    fin_cases i <;> fin_cases k <;> simp

def line (X V : Config 6) (t : ℝ) : Config 6 := X + t • V
def rate (X V : Config 6) (p : Pair) :=
  2 * ∑ k : Fin 3, (X p.1 k - X p.2 k) * (V p.1 k - V p.2 k)

theorem line_zero (X V : Config 6) : line X V 0 = X := by simp [line]

theorem q_line (X V : Config 6) (p : Pair) (t : ℝ) :
    q (line X V t) p = q X p + t * (rate X V p + t * q V p) := by
  simp [q,line,rate,sqDist,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 1500000 in
theorem slice_rigid {v : Slice}
    (h : ∀ p ∈ sides, rate octahedron (velocity v) p = 0) : v = 0 := by
  have hp : Real.sqrt (s/2) ≠ 0 :=
    (Real.sqrt_pos.mpr (show 0 < s/2 by linarith [s_bounds.1])).ne'
  have h02 := h (0,2) (by decide)
  have h03 := h (0,3) (by decide)
  have h12 := h (1,2) (by decide)
  have h13 := h (1,3) (by decide)
  have h04 := h (0,4) (by decide)
  have h05 := h (0,5) (by decide)
  have h14 := h (1,4) (by decide)
  have h15 := h (1,5) (by decide)
  have h24 := h (2,4) (by decide)
  have h25 := h (2,5) (by decide)
  have h34 := h (3,4) (by decide)
  have h35 := h (3,5) (by decide)
  simp [octahedron,rate,velocity,Fin.sum_univ_three,-mul_eq_zero] at h02 h03 h12 h13 h04 h05 h14 h15 h24 h25 h34 h35
  funext i
  change v i = 0
  apply (mul_eq_zero.mp (show Real.sqrt (s/2)*v i = 0 from ?_)).resolve_left hp
  fin_cases i <;> simp [-mul_eq_zero] <;>
    linarith only [h02,h03,h12,h13,h04,h05,h14,h15,h24,h25,h34,h35]

theorem velocity_injective : Function.Injective velocity := by
  intro v w he
  apply sub_eq_zero.mp
  apply slice_rigid
  rw [map_sub,he,sub_self]
  simp [rate]

theorem slice_dimension : Module.finrank ℝ (LinearMap.range velocity) = 12 := by
  rw [LinearMap.finrank_range_of_inj velocity_injective]
  simp [Slice]

end
end Pure3DLJ6
