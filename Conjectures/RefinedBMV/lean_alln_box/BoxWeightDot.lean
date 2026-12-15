import BoxIndexedFactors

namespace RefinedBMV.AllNCubic.Interior
open Finset

def boxIndexQWeight (as : List BoxAxisIndex) (b : ℤ) (beta : Array ℤ) (j : ℕ) : ℤ :=
  (as.map fun a => if a.q=j then a.weight*b^a.eps*beta[a.beta]?.getD 0 else 0).sum

def boxWeightDot (n : ℕ) (g q : Array ℤ) : ℤ :=
  ∑ j ∈ range n, if g[j]?.getD 0=0 then 0 else g[j]?.getD 0*q[j]?.getD 0

theorem box_weight_dot_eq (as : List BoxAxisIndex) (b : ℤ) (beta q g : Array ℤ) (n : ℕ)
    (hs : (as.map BoxAxisIndex.q).toFinset=range n)
    (hg : ∀ i : Fin n, boxIndexQWeight as b beta i.val=g[i.val]?.getD 0) :
    boxIndexPack as b (fun i => beta[i]?.getD 0) (fun i => q[i]?.getD 0)=boxWeightDot n g q := by
  simp only [boxIndexPack,boxGroupedSum,hs,boxWeightDot]
  apply sum_congr rfl; intro i hi
  change boxIndexQWeight as b beta i*(q[i]?.getD 0)=_
  rw [hg ⟨i,mem_range.mp hi⟩]
  split <;> simp_all

theorem box_major_index_support (as : List BoxAxisIndex) (n : ℕ)
    (hs : (as.map BoxAxisIndex.q).toFinset=range n) :
    ((as.map BoxAxisIndex.majorSigned).map BoxAxisIndex.q).toFinset=range n := by
  simpa only [List.map_map,Function.comp_def,BoxAxisIndex.majorSigned] using hs

end RefinedBMV.AllNCubic.Interior
