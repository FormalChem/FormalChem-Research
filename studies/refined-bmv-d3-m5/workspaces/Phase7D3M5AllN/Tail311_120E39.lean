import Tail311_120Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps39_0 : List (ℕ × Plan) :=
  [(6,(.one .original (.patch .sum (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),.direct⟩)))),
   (7,(.one .original (.patch .sum (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),.direct⟩)))),
   (8,(.one .original (.patch .sum (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct⟩))))]

private theorem check39_0 : ∀ j ∈ ps39_0.map Prod.fst, EntryDone .c120 .r311 fmt recd lines 39 j :=
  batch_done ps39_0 (by decide +kernel)

theorem done39 : Range (Done .c120 .r311 fmt recd lines exceptY) 39 40 :=
  finishRow (ps39_0.map Prod.fst) (by decide +kernel) check39_0

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
