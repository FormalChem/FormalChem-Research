module

public import FormalChemResearch.PerdewSunFx.Blocks.FirstBound
meta import FormalChemResearch.PerdewSunFx.Blocks.FirstBound
meta import FormalChemResearch.PerdewSunFx.Blocks.R00
meta import FormalChemResearch.PerdewSunFx.Blocks.M100
meta import FormalChemResearch.PerdewSunFx.NaturalDot
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def x0 : List ℕ := eval% dataR00.map (residue 18576)
@[expose] def y0 : List ℕ := eval% dataM100.map (residue 18576)
theorem x0_spec : x0 = dataR00.map (residue 18576) := by decide +kernel
theorem y0_spec : y0 = dataM100.map (residue 18576) := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
