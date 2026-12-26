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

@[expose] def mat0 : List ℤ := eval% arrange false

theorem mat0_eq : mat0 = matrixWords false := by
  rw [← arrange_eq]
  decide +kernel

end Blocks

end FormalChemResearch.PerdewSunFx.D128
