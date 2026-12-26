module

public import FormalChemResearch.PerdewSunFx.Sub120.Tiling
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip0
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip1
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip2
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip3

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 32768
set_option maxHeartbeats 0

@[expose] def tileCode0 : ℕ := 0x4000c28140a4

theorem certified0 : Certified wedge0 :=
  ⟨x0,y0,tileCode0,secants0,by decide +kernel⟩

@[expose] def tileCode1 : ℕ := 0x105000828020104939248000124a05028140a4

theorem certified1 : Certified wedge1 :=
  ⟨x1,y1,tileCode1,secants1,by decide +kernel⟩

@[expose] def tileCode2 : ℕ := 0x100829000828004140104204109248000104205028140a4

theorem certified2 : Certified wedge2 :=
  ⟨x2,y2,tileCode2,secants2,by decide +kernel⟩

@[expose] def tileCode3 : ℕ := 0x20a00829000804148004104240104204109248000104205028140a4

theorem certified3 : Certified wedge3 :=
  ⟨x3,y3,tileCode3,secants3,by decide +kernel⟩

end FormalChemResearch.PerdewSunFx.Sub120
