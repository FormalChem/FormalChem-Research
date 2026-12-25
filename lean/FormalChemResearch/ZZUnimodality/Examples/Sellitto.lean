module

public import FormalChemResearch.ZZUnimodality.Alternating

@[expose] public section
namespace FormalChemResearch.ZZ.Sellitto
open FormalChemResearch.ZZ

private instance (a b : Cell) : Decidable (Adj a b) := by unfold Adj; infer_instance

def attachList (H : Finset Cell) : List Cell → Finset Cell
  | [] => H
  | b::bs => attachList (insert b H) bs

private def validSteps (H : Finset Cell) : List Cell → Bool
  | [] => true
  | b::bs => decide (b ∉ H ∧ (H.filter (Adj b)).card = 1) && validSteps (insert b H) bs

private theorem legal_grow (H : Finset Cell) (bs : List Cell) (tree : Catacondensed H)
    (ok : validSteps H bs) : Catacondensed (attachList H bs) := by
  induction bs generalizing H with
  | nil => exact tree
  | cons b bs ih =>
    simp only [validSteps,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,eq⟩ := Finset.card_eq_one.mp ok.1.2
    have mem x : x ∈ H ∧ Adj b x ↔ x=a := by
      rw [← Finset.mem_filter,eq,Finset.mem_singleton]
    exact ih _ (tree.attach ok.1.1 ⟨a,(mem a).2 rfl,fun x hx => (mem x).1 hx⟩) ok.2

/-- Axial cell coordinates from Sellitto's C52, starting at (-3,1).
The remaining faces are in single-edge attachment order. -/
def coordinates : List Cell := [
  (-2,1), (-1,0), (0,0), (-1,-1), (0,1), (0,-2), (1,1), (1,2),
  (2,2), (0,3), (2,3), (3,1), (-1,3), (3,3), (1,4), (4,1),
  (3,0), (-2,4), (3,4), (1,5), (5,0), (4,-1), (-3,4), (4,4),
  (0,6), (6,0), (4,-2), (-4,5), (-3,3), (4,5), (0,7), (7,-1),
  (5,-3), (-5,5), (-4,3), (5,5), (3,6), (1,7), (-1,8), (8,-1),
  (7,-2), (6,-3), (5,-4), (5,6), (3,7), (1,8), (-1,9), (8,0),
  (8,-3), (7,-4), (4,-4)]

def sellittoC52 : Finset Cell := attachList {(-3,1)} coordinates

set_option maxRecDepth 20000 in
theorem sellitto_geometry : sellittoC52.card=52 ∧ Catacondensed sellittoC52 ∧ Alternating sellittoC52 := by
  refine ⟨by decide +kernel, legal_grow _ _ (.start _) (by decide +kernel), ?_⟩
  let parity (a : Cell) : ℕ :=
    if a+dir 0 ∈ sellittoC52 ∨ a+dir 2 ∈ sellittoC52 ∨ a+dir 4 ∈ sellittoC52 then 0 else 1
  exact ⟨parity,by dsimp only [parity]; decide +kernel⟩

theorem sellitto_C52_counts : (vertices sellittoC52).card = 210 ∧ (edges sellittoC52).card = 261 := by
  simpa only [sellitto_geometry.1] using counts sellitto_geometry.2.1

end FormalChemResearch.ZZ.Sellitto
