import Tail311_102Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps5_0 : List (ℕ × Plan) :=
  [(14,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))),
   (15,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))),
   (16,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))),
   (17,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))),
   (18,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check5_0 : ∀ j ∈ ps5_0.map Prod.fst, EntryDone .c102 .r311 fmt recd lines 5 j :=
  batch_done ps5_0 (by decide +kernel)

theorem done5 : Range (Done .c102 .r311 fmt recd lines exceptY) 5 6 :=
  finishRow (ps5_0.map Prod.fst) (by decide +kernel) check5_0

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
