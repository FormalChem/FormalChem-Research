import BoxAxisWordCache

namespace RefinedBMV.AllNCubic.Interior
open Finset

def BoxIndexedSource.betaWeight {s} (S : BoxIndexedSource s) (b : ℤ) (kb k j : ℕ) : ℤ :=
  (S.terms.map fun a => if a.q=j then a.weight*b^a.eps*(S.beta a.beta).whole kb k b else 0).sum

theorem box_whole_by_group {s} (S : BoxIndexedSource s) (b : ℤ) (kb lb stride k n : ℕ)
    (weights qwords : Array ℤ)
    (support : (S.terms.map BoxAxisIndex.q).toFinset = range n)
    (hw : ∀ j : Fin n, S.betaWeight b kb k j.val = weights[j.val]?.getD 0)
    (hq : ∀ j : Fin n, weights[j.val]?.getD 0=0 ∨ (S.q j.val).wholeQ lb stride b=qwords[j.val]?.getD 0) :
    S.wholeRow b kb lb stride k = ∑ j ∈ range n, weights[j]?.getD 0*qwords[j]?.getD 0 := by
  unfold BoxIndexedSource.wholeRow boxSparseDot
  rw [support]
  apply sum_congr rfl; intro j hj
  change (if S.betaWeight b kb k j=0 then 0 else S.betaWeight b kb k j*(S.q j).wholeQ lb stride b) = _
  rw [hw ⟨j,mem_range.mp hj⟩]
  obtain h|h := hq ⟨j,mem_range.mp hj⟩
  · simp only [Fin.val_mk] at h; simp [h]
  · simp only [Fin.val_mk] at h; rw [h]; split <;> simp_all

end RefinedBMV.AllNCubic.Interior
