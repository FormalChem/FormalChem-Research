module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M119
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

theorem s_16_44 : under 2417851639272150192995829 dataR16 dataM119 = true := by decide +kernel
theorem s_17_44 : under 2417851639288651902673463 dataR17 dataM119 = true := by decide +kernel
theorem s_18_44 : under 2417851639313979479574489 dataR18 dataM119 = true := by decide +kernel
theorem s_19_44 : under 2417851639355718768750340 dataR19 dataM119 = true := by decide +kernel
theorem s_20_44 : under 2417851639431722673969587 dataR20 dataM119 = true := by decide +kernel
theorem s_21_44 : under 2417851639593469843040282 dataR21 dataM119 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
