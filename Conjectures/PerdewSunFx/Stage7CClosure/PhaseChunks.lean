import Stage7CClosure.PhaseFreeze

namespace Stage7C.Phase.Vector

/-- Keep independent reductions small enough to release intermediate expressions. -/
theorem eight {f : Nat → Bool}
    (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true)
    (h4 : f 4 = true) (h5 : f 5 = true) (h6 : f 6 = true) (h7 : f 7 = true) :
    each f 8 = true := by
  simp only [each,h0,h1,h2,h3,h4,h5,h6,h7,Bool.and_true]

theorem extend {f : Nat → Bool} (n : Nat) (h : each f n = true)
    (w : each (fun j => f (n+j)) 4 = true) : each f (n+4) = true := by
  simp only [each,Bool.and_eq_true,true_and,Nat.add_zero] at w
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h,w.1.1.1⟩,w.1.1.2⟩,w.1.2⟩,w.2⟩

def pointCheck (r : Frame) (p : Panel) (i j : Nat) :=
  let diff := (residual r (argU p j) p.prices).add (collocate p i j)
  decide (diff.radius ≤ 2^160)

end Stage7C.Phase.Vector
