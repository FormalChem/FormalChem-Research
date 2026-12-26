module

public import FormalChemResearch.PerdewSunFx.Sub120.Tiling
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip8
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip9
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip10
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip11

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 32768
set_option maxHeartbeats 0

@[expose] def tileCode8 : ℕ := 0x20840821200821020849000821020848020840105004140108104209248000104206204109004108104248004104240105240020a0524

theorem certified8 : Certified wedge8 :=
  ⟨x8,y8,tileCode8,secants8,by decide +kernel⟩

@[expose] def tileCode9 : ℕ := 0x208408212008210208490008210208480208401050041c0104209248000104206204109004108104248004108104240105240020a0524

theorem certified9 : Certified wedge9 :=
  ⟨x9,y9,tileCode9,secants9,by decide +kernel⟩

@[expose] def tileCode10 : ℕ := 0x120840821200821020849000821020848020840105004020a40004209248000185104204108204109004108104248004108104240105240020a0524

theorem certified10 : Certified wedge10 :=
  ⟨x10,y10,tileCode10,secants10,by decide +kernel⟩

@[expose] def tileCode11 : ℕ := 0x104821200821020849000821020848020840105004020a41248000020a05024109004108104248004108104240185240020a0524

theorem certified11 : Certified wedge11 :=
  ⟨x11,y11,tileCode11,secants11,by decide +kernel⟩

end FormalChemResearch.PerdewSunFx.Sub120
