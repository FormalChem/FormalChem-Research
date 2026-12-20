import Tail311_102Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps4_0 : List (ℕ × Plan) :=
  [(15,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))),
   (16,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))),
   (17,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))),
   (18,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))),
   (19,(.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check4_0 : ∀ j ∈ ps4_0.map Prod.fst, EntryDone .c102 .r311 fmt recd lines 4 j :=
  batch_done ps4_0 (by decide +kernel)

theorem done4 : Range (Done .c102 .r311 fmt recd lines exceptY) 4 5 :=
  finishRow (ps4_0.map Prod.fst) (by decide +kernel) check4_0

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
