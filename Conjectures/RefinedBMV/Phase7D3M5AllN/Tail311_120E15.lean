import Tail311_120Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps15_0 : List (ℕ × Plan) :=
  [(6,(.one .original (.patch .sum (.leaf ⟨.direct,(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),.direct⟩)))),
   (7,(.one .original (.patch .sum (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct⟩)))),
   (8,(.one .swap (.binary ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct⟩))),
   (9,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check15_0 : ∀ j ∈ ps15_0.map Prod.fst, EntryDone .c120 .r311 fmt recd lines 15 j :=
  batch_done ps15_0 (by decide +kernel)

theorem done15 : Range (Done .c120 .r311 fmt recd lines exceptY) 15 16 :=
  finishRow (ps15_0.map Prod.fst) (by decide +kernel) check15_0

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
