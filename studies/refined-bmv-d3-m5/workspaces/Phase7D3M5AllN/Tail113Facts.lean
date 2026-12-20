import Tail113Words
import TailRow

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Code
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem row_eq : matchesRow table .c102 .r113 = true := by
  have h := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact of_fragments (q:=.c102) (k:=.r113) pieces_eq packed_eq rfl h.1 h.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem grid_ok : ValidGrid fmt recd = true := by decide +kernel
theorem moves_ok : recd.moves.all (flaggedMoves exceptY) = true := by decide +kernel
theorem length_ok : table.length = 20 := by decide +kernel

theorem all_stripes
    (h : ∀ i : ℕ, i < 20 → Stripe fmt recd exceptY table[i]!.2) :
    ∀ m ∈ table, Stripe fmt recd exceptY m.2 := by
  intro m hm
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  have ht := h i (by rwa [← length_ok])
  rwa [getElem!_pos table i hi,he] at ht

#print axioms row_eq

end RefinedBMV.Phase7H.Newton.Sweep.R113
