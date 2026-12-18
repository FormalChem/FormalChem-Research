import FrozenMirror

/-! # Composition moments

Combinatorial facts about the weak-composition index set `compositions n m` used
by `kappaKernel`/`deltaKernel`, re-established against the narrow import set so
the shared continuum modules need not pull in the blanket `import Mathlib` of
the frozen `Foundation`.

These are the narrow-import re-proofs of the frozen `mem_compositions`,
`card_compositions`, and the permutation invariance of the two kernels. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase5R3

open Matrix
open scoped BigOperators
noncomputable section

open RefinedBMV.Phase5R3.Mirror

variable {d n m : ℕ}

@[simp] theorem mem_compositions {n m : ℕ} {c : Fin m → ℕ} :
    c ∈ compositions n m ↔ ∑ j, c j = n := by
  simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact and_iff_right_of_imp fun h j => Nat.lt_succ_of_le (h ▸ Finset.single_le_sum
    (f := c) (fun i _ => Nat.zero_le (c i)) (Finset.mem_univ j))

theorem card_compositions (n m : ℕ) (hm : 1 ≤ m) :
    (compositions n m).card = Nat.choose (n + m - 1) (m - 1) := by
  classical
  have he : compositions n m = (Finset.univ : Finset (Fin m)).piAntidiag n := by
    ext c
    simp [Finset.mem_piAntidiag]
  rw [he, ← Finset.map_sym_eq_piAntidiag, Finset.card_map]
  rw [show (Finset.univ : Finset (Fin m)).sym n = Finset.univ by ext; simp]
  rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm m n]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem compositions_card_ne_zero (n m : ℕ) (hm : 1 ≤ m) :
    ((compositions n m).card : ℝ) ≠ 0 := by
  rw [card_compositions n m hm]
  exact_mod_cast Nat.choose_ne_zero (by omega)

/-- The `kappaKernel` is invariant under relabelling of the composition
coordinates. -/
theorem kappaKernel_perm (n m : ℕ) (x : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    kappaKernel n m (x ∘ e) = kappaKernel n m x := by
  classical
  unfold kappaKernel
  congr 1
  refine Finset.sum_nbij' (fun c => c ∘ e.symm) (fun c => c ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_compositions]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Equiv.symm e) c]
    exact mem_compositions.mp hc
  · intro c hc
    rw [mem_compositions]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e c]
    exact mem_compositions.mp hc
  · intro c _
    ext j
    simp
  · intro c _
    ext j
    simp
  · intro c _
    simp only [Function.comp_apply]
    simpa only [Equiv.symm_apply_apply] using
      (Equiv.prod_comp e (fun j => x j ^ c (e.symm j)))

/-- The gap kernel `deltaKernel` is invariant under relabelling of the
composition coordinates. -/
theorem deltaKernel_perm (n m : ℕ) (x : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    deltaKernel n m (x ∘ e) = deltaKernel n m x := by
  rw [deltaKernel, deltaKernel, kappaKernel_perm]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp e x]

end
end RefinedBMV.Phase5R3
