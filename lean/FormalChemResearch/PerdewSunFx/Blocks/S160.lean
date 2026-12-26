module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17
public import FormalChemResearch.PerdewSunFx.Blocks.R18
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_16_16 : under 2417851639238051808084827 dataR16 dataM016 = true := by decide +kernel
theorem s_17_16 : under 2417851639245250538914371 dataR17 dataM016 = true := by decide +kernel
theorem s_18_16 : under 2417851639256299479432467 dataR18 dataM016 = true := by decide +kernel
theorem s_19_16 : under 2417851639274507890176762 dataR19 dataM016 = true := by decide +kernel
theorem s_20_16 : under 2417851639307663948934063 dataR20 dataM016 = true := by decide +kernel
theorem s_21_16 : under 2417851639378224779013317 dataR21 dataM016 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
