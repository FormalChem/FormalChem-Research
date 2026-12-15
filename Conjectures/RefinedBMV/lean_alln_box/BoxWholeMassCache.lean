import BoxFastSourceData

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_whole_mass_cached {s} (S : BoxIndexedSource s) (kb lb k nb nq : ℕ) (v w : Array ℤ)
    (bounds : ∀ a ∈ S.terms, a.beta<nb ∧ a.q<nq)
    (hb : ∀ i : Fin nb, (∑ j ∈ range (k+1), (S.beta i.val).whole kb j (-1))=v[i.val]?.getD 0)
    (hq : ∀ i : Fin nq, (S.q i.val).wholeNorm lb=w[i.val]?.getD 0) :
    S.wholeTotal kb lb k = (S.terms.map fun a => |a.weight| * v[a.beta]?.getD 0*w[a.q]?.getD 0).sum := by
  have dot (as : List BoxAxisIndex) (f : BoxAxisIndex → ℤ) (q : ℕ → ℤ) :
      boxSparseDot as f q=(as.map fun a => f a*q a.q).sum := by
    rw [←box_grouped_sum_eq as BoxAxisIndex.q f q]
    apply sum_congr rfl; intro j _
    dsimp only
    split <;> simp_all
  rw [BoxIndexedSource.wholeTotal,dot]
  apply congrArg List.sum
  apply List.map_congr_left; intro a ha
  rw [hb ⟨a.beta,(bounds a ha).1⟩,hq ⟨a.q,(bounds a ha).2⟩]

end RefinedBMV.AllNCubic.Interior
