module

public import FormalChemResearch.CoupledCluster.Hypersurface

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {d v : ℕ}

def singlesOff (t : Exc d v 2 → K) : Var d v → K := Sum.elim (fun _ => 0) t

theorem fourth_off (t : Exc d v 2 → K) (z : Exc d v 4) :
    eval (singlesOff t) (coefficient 4 z) = eval t (CCD.quadric z) := by
  have h : (fun i => eval (singlesOff t) (coefficient 2 i)) = -t := by
    funext i
    rw [coefficient, map_sub, map_mul, eval_wedge]
    simp [single, double, singlesOff, wedge]
  have e : wedge t (-t) z = -wedge t t z := by
    simp [wedge, ← Finset.sum_neg_distrib, neg_ite]
  rw [coefficient, map_mul, map_sub, map_mul, eval_wedge, eval_wedge, h,
    CCD.quadric, map_mul, eval_wedge]
  have g : ∀ f : Exc d v 3 → K, wedge (p := 1) (fun _ => 0) f z = 0 := by
    intro f
    simp [wedge]
  simp only [single, double, eval_X, singlesOff, Sum.elim_inl, Sum.elim_inr, g, e, eval_C,
    map_ofNat, Nat.cast_one]
  ring

theorem singles_off_iff (t : Exc d v 2 → K) (hd : 4 ≤ d) :
    equations d v K ≤ RingHom.ker (eval (singlesOff t)) ↔
      CCD.locus d v K ≤ RingHom.ker (eval t) := by
  constructor
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨z, rfl⟩
    change eval t (CCD.quadric z) = 0
    rw [← fourth_off]
    exact h (Ideal.subset_span ⟨4, by decide, hd, z, rfl⟩)
  · intro h
    refine slice_inclusion.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    change eval (singlesOff t) (slice d v K i) = 0
    cases i with
    | inl i => simp [slice, single, singlesOff]
    | inr i =>
      change eval (singlesOff t) (coefficient 4 i) = 0
      rw [fourth_off]
      exact h (Ideal.subset_span ⟨i, rfl⟩)

end FormalChemResearch.CoupledCluster
