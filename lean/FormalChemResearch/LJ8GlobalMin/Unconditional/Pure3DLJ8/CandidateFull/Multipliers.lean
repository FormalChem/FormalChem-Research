module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.OutsideRow
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Gram
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Tensor

@[expose] public section
set_option warningAsError false

/-! Integer dual directions derived from the v2 candidate archive,
doi:10.5281/zenodo.25106407 (CC BY 4.0). Each inequality and the
strict residual are checked with outward-rounded distance bounds. -/

open LJ8SoundnessKernel MorseAnd2DLJ.Pilot
namespace Pure3DLJ8.Replay.Candidate
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 600000000
set_option linter.unusedVariables false


theorem one_eval (X : Config 8) : 0 ≤ eval X ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]

/-- Group all RLT and localized Gram multipliers with a common endpoint
before lifting. This avoids repeated computation of long rows of zeroes. -/
def combine (u v : Form) : Form :=
  ⟨u.v0+v.v0, u.v1+v.v1, u.v2+v.v2, u.v3+v.v3, u.v4+v.v4, u.v5+v.v5, u.v6+v.v6, u.v7+v.v7, u.v8+v.v8, u.v9+v.v9, u.v10+v.v10, u.v11+v.v11, u.v12+v.v12, u.v13+v.v13, u.v14+v.v14, u.v15+v.v15, u.v16+v.v16, u.v17+v.v17, u.v18+v.v18, u.v19+v.v19, u.v20+v.v20, u.v21+v.v21, u.v22+v.v22, u.v23+v.v23, u.v24+v.v24, u.v25+v.v25, u.v26+v.v26, u.v27+v.v27, u.v28+v.v28⟩

def weight (w : ℕ) (u : Form) : Form :=
  ⟨w*u.v0, w*u.v1, w*u.v2, w*u.v3, w*u.v4, w*u.v5, w*u.v6, w*u.v7, w*u.v8, w*u.v9, w*u.v10, w*u.v11, w*u.v12, w*u.v13, w*u.v14, w*u.v15, w*u.v16, w*u.v17, w*u.v18, w*u.v19, w*u.v20, w*u.v21, w*u.v22, w*u.v23, w*u.v24, w*u.v25, w*u.v26, w*u.v27, w*u.v28⟩

theorem combine_ok {X : Config 8} {u v : Form} (hu : 0 ≤ eval X u) (hv : 0 ≤ eval X v) :
    0 ≤ eval X (combine u v) := by
  convert add_nonneg hu hv using 1
  simp [eval, combine]
  ring

theorem weight_ok {X : Config 8} {u : Form} (hu : 0 ≤ eval X u) (w : ℕ) :
    0 ≤ eval X (weight w u) := by
  convert mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hu using 1
  simp [eval, weight]
  ring

end
end Pure3DLJ8.Replay.Candidate
