module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA01 : List ℤ := eval% panelsOf true (compress (angularRows (35769024512,71605157888)))

theorem checkedA01 : pass true (angularRows (35769024512,71605157888)) dataA01 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
