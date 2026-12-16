import Tail122_102Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private def ps56_0 : List (ℕ × Plan) :=
  [(6,(.one .reverse (.patch .sum (.leaf ⟨(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))))))))))))))))⟩)))),
   (7,(.one .original (.binary ⟨(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩)))]

private theorem check56_0 : ∀ j ∈ ps56_0.map Prod.fst, EntryDone .c102 .r122 fmt recd lines 56 j :=
  batch_done ps56_0 (by decide +kernel)

theorem done56 : Range (Done .c102 .r122 fmt recd lines exceptY) 56 57 :=
  finishRow (ps56_0.map Prod.fst) (by decide +kernel) check56_0

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
