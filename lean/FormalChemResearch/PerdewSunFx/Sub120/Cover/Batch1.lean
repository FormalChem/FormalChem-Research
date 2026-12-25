module

public import FormalChemResearch.PerdewSunFx.Sub120.Tiling
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip4
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip5
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip6
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip7

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 32768
set_option maxHeartbeats 0

@[expose] def tileCode4 : ℕ := 0x20a00820849000925024148004108104240104204189248000184205038020a4010524

theorem certified4 : Certified wedge4 :=
  ⟨x4,y4,tileCode4,secants4,by decide +kernel⟩

@[expose] def tileCode5 : ℕ := 0x20a00820849000821024904248004108104240104204189248000184205004148020a4010524

theorem certified5 : Certified wedge5 :=
  ⟨x5,y5,tileCode5,secants5,by decide +kernel⟩

@[expose] def tileCode6 : ℕ := 0x208212008210208490008210208480241089042401042041081042092480001042042070041c8004140e4010524

theorem certified6 : Certified wedge6 :=
  ⟨x6,y6,tileCode6,secants6,by decide +kernel⟩

@[expose] def tileCode7 : ℕ := 0x20840821200821020849000821020848020840105104108204044108104209248000104204204109006104248004104240105240020a0524

theorem certified7 : Certified wedge7 :=
  ⟨x7,y7,tileCode7,secants7,by decide +kernel⟩

end FormalChemResearch.PerdewSunFx.Sub120
