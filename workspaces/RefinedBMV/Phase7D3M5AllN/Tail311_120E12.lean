import Tail311_120Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps12_0 : List (ℕ × Plan) :=
  [(7,(.one .original (.binary ⟨.direct,(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))),
   (8,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct⟩))),
   (9,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))),
   (10,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check12_0 : ∀ j ∈ ps12_0.map Prod.fst, EntryDone .c120 .r311 fmt recd lines 12 j :=
  batch_done ps12_0 (by decide +kernel)

theorem done12 : Range (Done .c120 .r311 fmt recd lines exceptY) 12 13 :=
  finishRow (ps12_0.map Prod.fst) (by decide +kernel) check12_0

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
