module

public import FormalChemResearch.PerdewSunFx.GramPacking
meta import FormalChemResearch.PerdewSunFx.GramPacking

meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Only a proposal. The equality below is independently reduced by the kernel. -/
@[expose] def gramCache : List ℤ := eval% lines128

theorem gram_cache : lines128 = gramCache := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128
