import Tail311_120Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps9_0 : List (ℕ × Plan) :=
  [(10,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check9_0 : ∀ j ∈ ps9_0.map Prod.fst, EntryDone .c120 .r311 fmt recd lines 9 j :=
  batch_done ps9_0 (by decide +kernel)

theorem done9 : Range (Done .c120 .r311 fmt recd lines exceptY) 9 10 :=
  finishRow (ps9_0.map Prod.fst) (by decide +kernel) check9_0

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
