module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA00 : List ℤ := eval% panelsOf true (compress (angularRows (0,35769024512)))

theorem checkedA00 : pass true (angularRows (0,35769024512)) dataA00 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
