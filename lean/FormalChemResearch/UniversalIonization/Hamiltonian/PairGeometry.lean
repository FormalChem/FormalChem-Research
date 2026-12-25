module

public import FormalChemResearch.UniversalIonization.Operator.Model

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.RealHamiltonian

open OAI.CoulombAtom

/-- The upper truncation makes the two-particle weight bounded while retaining
the strict triangle inequality on configurations with non-antiparallel sites. -/
noncomputable def pairWeight (x y : Space) : ℝ :=
  min 2 ((‖x‖ + ‖y‖) / ‖x - y‖)

theorem pairWeight_ge_one {x y : Space} (h : x ≠ y) : 1 ≤ pairWeight x y := by
  apply le_min (by norm_num)
  simpa only [one_mul] using (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mpr
    (show 1 * ‖x - y‖ ≤ ‖x‖ + ‖y‖ by simpa using norm_sub_le x y)

private theorem antiparallel_of_weight_le_one {x y : Space} (h : x ≠ y)
    (hw : pairWeight x y ≤ 1) : SameRay ℝ x (-y) := by
  have hq := (min_le_iff.mp hw).resolve_left (by norm_num)
  have he := (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mp hq
  apply sameRay_iff_norm_add.mpr
  rw [← sub_eq_add_neg, norm_neg]
  exact (norm_sub_le ..).antisymm (by linarith)

theorem exists_pairWeight_gt_one {N : ℕ} (hN : 3 ≤ N) (x : Configuration N)
    (hd : Function.Injective x) (hz : ∀ i, x i ≠ 0) :
    ∃ i j : Fin N, i ≠ j ∧ 1 < pairWeight (x i) (x j) := by
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  let c : Fin N := ⟨2, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a, c] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b, c] at this
  by_contra! h
  have rab := antiparallel_of_weight_le_one (hd.ne hab) (h a b hab)
  have rac := antiparallel_of_weight_le_one (hd.ne hac) (h a c hac)
  have rbc := antiparallel_of_weight_le_one (hd.ne hbc) (h b c hbc)
  have r : SameRay ℝ (x b) (x c) :=
    (rab.symm.trans rac (fun he => (hz a he).elim)).of_neg
  exact hz c (eq_zero_of_sameRay_self_neg (r.symm.trans rbc (fun he => (hz b he).elim)))

end AtomicIonization.RealHamiltonian
