module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_21_20 : under 2417851639432875161846555 dataR21 dataM020 = true := by decide +kernel
theorem s_22_20 : under 2417851639695031477155696 dataR22 dataM020 = true := by decide +kernel
theorem s_23_20 : under 2417851641138393089674927 dataR23 dataM020 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
