module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA04 : List ℤ := eval% panelsOf true (compress (angularRows (143814295552,180388626432)))

theorem checkedA04 : pass true (angularRows (143814295552,180388626432)) dataA04 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
