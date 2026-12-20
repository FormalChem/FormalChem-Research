import Tail311_102Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps52_0 : List (ℕ × Plan) :=
  [(6,(.one .original (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))))),
   (7,(.one .original (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))))),
   (8,(.one .original (.binary ⟨(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (9,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check52_0 : ∀ j ∈ ps52_0.map Prod.fst, EntryDone .c102 .r311 fmt recd lines 52 j :=
  batch_done ps52_0 (by decide +kernel)

theorem done52 : Range (Done .c102 .r311 fmt recd lines exceptY) 52 53 :=
  finishRow (ps52_0.map Prod.fst) (by decide +kernel) check52_0

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
