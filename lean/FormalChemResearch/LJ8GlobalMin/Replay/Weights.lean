module

public import FormalChemResearch.LJ8GlobalMin.Replay.OrderRows

@[expose] public section

open LJ8SoundnessKernel Pure3DLJ8 Pure3DLJ8.Replay MorseAnd2DLJ.Pilot
namespace AllNonCandidate
noncomputable section

-- Multiply the 29 coefficients before forming the 435 products.
def scale (a : ℕ) (u : Form) : Form :=
  ⟨a*u.v0, a*u.v1, a*u.v2, a*u.v3, a*u.v4, a*u.v5, a*u.v6, a*u.v7, a*u.v8, a*u.v9,
   a*u.v10, a*u.v11, a*u.v12, a*u.v13, a*u.v14, a*u.v15, a*u.v16, a*u.v17, a*u.v18, a*u.v19,
   a*u.v20, a*u.v21, a*u.v22, a*u.v23, a*u.v24, a*u.v25, a*u.v26, a*u.v27, a*u.v28⟩

set_option maxHeartbeats 1000000 in
theorem scale_eval (a : ℕ) (X : Config 8) (u : Form) :
    eval X (scale a u) = a * eval X u := by
  simp only [scale,eval]
  push_cast
  ring

theorem weighted {X : Config 8} {u v : Form} (a : ℕ)
    (h : 0 ≤ eval X u) (g : 0 ≤ eval X v) :
    Valid (lift X) (prod (scale a u) v) :=
  positive (by rw [scale_eval]; exact mul_nonneg (by positivity) h) g

theorem weightedSquare (X : Config 8) (a : ℕ) (u : Form) :
    Valid (lift X) (prod (scale a u) u) := by
  unfold Valid
  rw [product,scale_eval,mul_assoc]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)

end
end AllNonCandidate
