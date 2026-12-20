import DirectReplay

namespace RefinedBMV.Phase5R5

def Covers (s : AffineSource) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ B K d, directCheck s i B K d = true

theorem Covers.empty (s : AffineSource) (n : ℕ) : Covers s n n := by
  intro i hl hh
  omega

theorem Covers.cons {s : AffineSource} {lo hi B K d : ℕ}
    (ok : directCheck s lo B K d = true) (rest : Covers s (lo+1) hi) : Covers s lo hi := by
  intro i hl hh
  rcases eq_or_lt_of_le hl with rfl|h
  · exact ⟨B,K,d,ok⟩
  · exact rest i h hh

theorem certified_of_cover {s : AffineSource} {n : ℕ} (hn : s.ys.length = n)
    (h : Covers s 0 n) : Certified s :=
  certified_of_checks s fun i => h i.val (Nat.zero_le _) (hn ▸ i.isLt)

end RefinedBMV.Phase5R5
