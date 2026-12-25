module

public import FormalChemResearch.ZZUnimodality.ArmGraph

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ.Comb
open Finset Polynomial
open scoped Classical

def arms (a b : ℕ) := segment 0 a b ∪ segment 1 a b ∪ segment 2 a b

theorem arms_mem (x : Cell) (a b : ℕ) :
    x ∈ arms a b ↔ ∃ j, 3*a ≤ j ∧ j < 3*b ∧ point j = x := by
  simp only [arms,segment,mem_union,mem_image,mem_Ico,atIndex]
  constructor
  · rintro ((⟨n,hn,rfl⟩|⟨n,hn,rfl⟩)|⟨n,hn,rfl⟩) <;>
      exact ⟨_,by omega,by omega,rfl⟩
  · rintro ⟨j,hj,hj',rfl⟩
    have h : a ≤ j/3 ∧ j/3 < b := by omega
    rcases show j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 by omega with h0|h0|h0
    · exact Or.inl (Or.inl ⟨j/3,h,congrArg point (by omega)⟩)
    · exact Or.inl (Or.inr ⟨j/3,h,congrArg point (by omega)⟩)
    · exact Or.inr ⟨j/3,h,congrArg point (by omega)⟩

theorem arms_product (a b : ℕ) : shifted (arms a b) = F 0 a b * F 1 a b * F 2 a b := by
  have hd {i j : Fin 3} (hne : i ≠ j) (x : Cell) (hx : x ∈ segment i a b)
      (y : Cell) (hy : y ∈ segment j a b) : x ≠ y ∧ ¬Adj x y := by
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    obtain ⟨m,_,rfl⟩ := mem_image.mp hy
    exact separate (by omega)
  rw [arms,shifted_mul,shifted_mul _ _ (hd (by decide : (0 : Fin 3) ≠ 1))]
  · rfl
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact hd (by decide : (0 : Fin 3) ≠ 2) x h
    · exact hd (by decide : (1 : Fin 3) ≠ 2) x h

theorem shifted_comb (k : ℕ) : shifted (comb k) = model k := by
  let b := 6*k+1
  have he : comb k = insert (0,0) (arms 0 b) := by
    unfold comb shape
    congr 1
    ext x
    simp [arms_mem,mem_image,show 3*b = 18*k+3 by unfold b; omega]
  have hn : (0,0) ∉ arms 0 b := by
    rw [arms_mem]
    rintro ⟨j,_,_,hj⟩
    exact (central j).1 hj
  have ha : avoid lattice (0,0) (arms 0 b) = arms 1 b := by
    ext x
    simp only [avoid,mem_filter,arms_mem]
    constructor
    · rintro ⟨⟨j,_,hj,rfl⟩,h⟩
      exact ⟨j,le_of_not_gt fun e => h (SimpleGraph.Adj.symm (G := lattice)
        ((central j).2.mpr e)),hj,rfl⟩
    · rintro ⟨j,hj,hu,rfl⟩
      exact ⟨⟨j,by omega,hu,rfl⟩,fun h => (not_lt.mpr hj) ((central j).2.mp h.symm)⟩
  have hf (i : Fin 3) : F i 0 b = (transfer k).1 ∧ F i 1 b = (transfer k).2 := by
    have h := arm_transfer i k 0 rfl
    simp only [zero_add] at h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  rw [he,shifted_add hn,ha,arms_product,arms_product,model]
  simp only [(hf 0).1,(hf 1).1,(hf 2).1,(hf 0).2,(hf 1).2,(hf 2).2]
  ring

theorem shifted_unbounded (M : ℕ) :
    ∃ k i, M * (shifted (comb k)).coeff (i+1)^2 <
      (shifted (comb k)).coeff i * (shifted (comb k)).coeff (i+2) := by
  simp only [shifted_comb]
  exact unbounded M

end FormalChemResearch.ZZ.Comb
