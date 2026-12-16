import Tail122_102Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps38_0 : List (ℕ × Plan) :=
  [(6,(.one .original (.patch .sum (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf))⟩))))),
   (7,(.one .original (.binary ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),.direct,.direct,.direct,.direct,.direct⟩)))]

private theorem check38_0 : ∀ j ∈ ps38_0.map Prod.fst, EntryDone .c102 .r122 fmt recd lines 38 j :=
  batch_done ps38_0 (by decide +kernel)

theorem done38 : Range (Done .c102 .r122 fmt recd lines exceptY) 38 39 :=
  finishRow (ps38_0.map Prod.fst) (by decide +kernel) check38_0

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
