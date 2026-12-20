import Tail221_102Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps30_0 : List (ℕ × Plan) :=
  [(6,(.one .original (.patch .sum (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf))⟩))))),
   (7,(.one .original (.patch .sum (.fork (.fork (.fork (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf))⟩))))),
   (8,(.one .original (.patch .sum (.fork (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩))))),
   (9,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (10,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))),
   (11,(.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check30_0 : ∀ j ∈ ps30_0.map Prod.fst, EntryDone .c102 .r221 fmt recd lines 30 j :=
  batch_done ps30_0 (by decide +kernel)

theorem done30 : Range (Done .c102 .r221 fmt recd lines exceptY) 30 31 :=
  finishRow (ps30_0.map Prod.fst) (by decide +kernel) check30_0

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
