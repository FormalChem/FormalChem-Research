module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.R17
public import FormalChemResearch.PerdewSunFx.Blocks.R18
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_17_45 : under 2417851639283663850273000 dataR17 dataM120 = true := by decide +kernel
theorem s_18_45 : under 2417851639307350405318572 dataR18 dataM120 = true := by decide +kernel
theorem s_19_45 : under 2417851639346385326601814 dataR19 dataM120 = true := by decide +kernel
theorem s_20_45 : under 2417851639417464794317542 dataR20 dataM120 = true := by decide +kernel
theorem s_21_45 : under 2417851639568732056820777 dataR21 dataM120 = true := by decide +kernel
theorem s_22_45 : under 2417851639991893318767250 dataR22 dataM120 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
