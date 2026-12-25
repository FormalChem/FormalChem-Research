module

public import FormalChemResearch.ZZUnimodality.CombFamily
public import FormalChemResearch.ZZUnimodality.Geometry

@[expose] public section
namespace FormalChemResearch.ZZ

def Alternating (H : System) : Prop :=
  ∃ phase : Cell → ℕ, ∀ a ∈ H, ∀ i : Fin 6, a + dir i ∈ H → i.val % 2 = phase a

def residue (a : Cell) : ℤ := (a.1-a.2)%3

theorem alternating_of_residues {H : System} (h : ∀ a ∈ H, residue a ≤ 1) :
    Alternating H := by
  refine ⟨fun a => (residue a).toNat, ?_⟩
  intro a ha i hi
  have h1 := h a ha
  have h2 := h _ hi
  fin_cases i <;> simp [residue, dir] at h1 h2 ⊢ <;> omega

namespace Comb

theorem rot_residue (a : Cell) : residue (rot a) = residue a := by
  unfold residue rot
  dsimp
  omega

theorem arm_residue (n : ℕ) : residue (arm n) ≤ 1 := by
  unfold arm
  dsimp only
  split_ifs <;> simp [residue]

theorem residues (k : ℕ) : ∀ a ∈ comb k, residue a ≤ 1 := by
  intro a ha
  rcases Finset.mem_insert.mp ha with h | h
  · subst a; decide
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp h
  unfold point turn
  split_ifs <;> simp [rot_residue,arm_residue]

theorem alternating (k : ℕ) : Alternating (comb k) := alternating_of_residues (residues k)

theorem structure_counts (k : ℕ) :
    IsBenzenoid (comb k) ∧ (vertices (comb k)).card = 72*k+18 ∧
      (edges (comb k)).card = 90*k+21 := by
  have h := counts (comb_catacondensed k)
  rw [comb_card] at h
  exact ⟨benzenoid (comb_catacondensed k),by omega⟩

end Comb
end FormalChemResearch.ZZ
