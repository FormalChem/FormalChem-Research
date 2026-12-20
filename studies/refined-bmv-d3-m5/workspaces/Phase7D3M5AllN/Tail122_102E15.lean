import Tail122_102Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps15_0 : List (ℕ × Plan) :=
  [(6,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (7,(.one .swap (.binary ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (8,(.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (9,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (12,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (13,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (14,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check15_0 : ∀ j ∈ ps15_0.map Prod.fst, EntryDone .c102 .r122 fmt recd lines 15 j :=
  batch_done ps15_0 (by decide +kernel)

theorem done15 : Range (Done .c102 .r122 fmt recd lines exceptY) 15 16 :=
  finishRow (ps15_0.map Prod.fst) (by decide +kernel) check15_0

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
