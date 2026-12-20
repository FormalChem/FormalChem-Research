import Tail131_120Words
import TailRow

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

open Code

theorem row_eq : matchesRow table .c120 .r131 = true := by
  have h := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact of_fragments (q:=.c120) (k:=.r131) pieces_eq packed_eq rfl h.1 h.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem grid_ok : ValidGrid fmt recd = true := by decide +kernel
theorem moves_ok : recd.moves.all (flaggedMoves exceptY) = true := by decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R131_120
