import Tail311_102Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps10_0 : List (ℕ × Plan) :=
  [(10,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (11,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (12,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))),
   (13,(.one .original (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct⟩))))),
   (14,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))),
   (15,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))),
   (16,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))),
   (17,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (18,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (19,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (20,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (21,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (22,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (23,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check10_0 : ∀ j ∈ ps10_0.map Prod.fst, EntryDone .c102 .r311 fmt recd lines 10 j :=
  batch_done ps10_0 (by decide +kernel)

theorem done10 : Range (Done .c102 .r311 fmt recd lines exceptY) 10 11 :=
  finishRow (ps10_0.map Prod.fst) (by decide +kernel) check10_0

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
