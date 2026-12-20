import BorderSymmetry
import Boundary

namespace RefinedBMV.Phase5R5
noncomputable section

def SortedRows (n : ℕ) : Prop :=
  ∀ (a : V), (∀ i, 0 < a i) → a 0 < a 1 → a 1 < a 2 →
    ∃ g h k, 0 < g ∧ 0 < h ∧ 0 < k ∧ NineRows (slots n a) g h k

private def BorderPositive (n : ℕ) (a : V) : Prop :=
  ∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ borderPoly (slots n a) x y z

private theorem exchange01 {n : ℕ} {a : V}
    (h : BorderPositive n ![a 1,a 0,a 2]) : BorderPositive n a := by
  intro x y z hx hy hz
  rw [← border_swap01]; exact h x z y hx hz hy

private theorem exchange12 {n : ℕ} {a : V}
    (h : BorderPositive n ![a 0,a 2,a 1]) : BorderPositive n a := by
  intro x y z hx hy hz
  rw [← border_swap12]; exact h y x z hy hx hz

private theorem border_all {n : ℕ} (hn : 1 ≤ n) (rows : SortedRows n)
    {a : V} (ha : ∀ i, 0 < a i) (hi : Function.Injective a) : BorderPositive n a := by
  have sorted (v : V) (hv : ∀ i, 0 < v i) (h : v 0 < v 1) (j : v 1 < v 2) :
      BorderPositive n v := by
    have hinj : Function.Injective v := by
      intro i k he
      have h02 := h.trans j
      fin_cases i <;> fin_cases k <;> first | rfl | (simp at he; linarith)
    obtain ⟨g,l,k,hg,hl,hk,r⟩ := rows v hv h j
    exact fun _ _ _ => border_nonneg (binary_boundary hn hv hinj) hg hl hk r
  have h01 := lt_or_gt_of_ne (hi.ne (by decide : (0:Idx) ≠ 1))
  have h02 := lt_or_gt_of_ne (hi.ne (by decide : (0:Idx) ≠ 2))
  have h12 := lt_or_gt_of_ne (hi.ne (by decide : (1:Idx) ≠ 2))
  rcases h01 with h01|h01
  · rcases h12 with h12|h12
    · exact sorted a ha h01 h12
    · rcases h02 with h02|h02
      · apply exchange12
        exact sorted _ (by intro i; fin_cases i <;> exact ha _) h02 h12
      · apply exchange12; apply exchange01
        exact sorted _ (by intro i; fin_cases i <;> exact ha _) h02 h01
  · rcases h02 with h02|h02
    · apply exchange01
      exact sorted _ (by intro i; fin_cases i <;> exact ha _) h01 h02
    · rcases h12 with h12|h12
      · apply exchange01; apply exchange12
        exact sorted _ (by intro i; fin_cases i <;> exact ha _) h12 h02
      · apply exchange01; apply exchange12; apply exchange01
        exact sorted _ (by intro i; fin_cases i <;> exact ha _) h12 h01

theorem strict_of_rows {n : ℕ} (hn : 1 ≤ n) (rows : SortedRows n) : StrictAlgebra n := by
  intro a B ha hi _ hb
  refine ⟨binary_edge_posDef hn ha hi hb, ?_⟩
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 16)
  rw [border_expansion]
  exact border_all hn rows ha hi _ _ _ (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)

end
end RefinedBMV.Phase5R5
