module

public import FormalChemResearch.PerdewSunFx.MatrixStorage

meta import FormalChemResearch.PerdewSunFx.MatrixStorage
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

namespace Blocks

@[expose] def mat1 : List ℤ := eval% arrange true

theorem mat1_eq : mat1 = matrixWords true := by
  rw [← arrange_eq]
  decide +kernel

end Blocks

end FormalChemResearch.PerdewSunFx.D128
