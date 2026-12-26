module

public import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import FormalChemResearch.PerdewSunFx.ProjectBlock
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def dataA03 : List ℤ := eval% panelsOf true (compress (angularRows (107575508992,143814295552)))

theorem checkedA03 : pass true (angularRows (107575508992,143814295552)) dataA03 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
