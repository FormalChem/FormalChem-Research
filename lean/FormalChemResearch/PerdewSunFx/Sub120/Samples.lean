module

public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order8
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order12
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order18
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order24
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order32
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order42
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order52
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order64
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order80
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order98
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order120
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order150
public import FormalChemResearch.PerdewSunFx.Sub120.Samples.Order204

public section
namespace FormalChemResearch.PerdewSunFx.Sub120.Samples

set_option maxRecDepth 32768

@[expose] def blocks : List (List ℕ) :=
  [words8, words12, words18, words24, words32, words42, words52, words64, words80, words98, words120, words150, words204]

theorem count : blocks.flatten.length = 6768 := by decide +kernel

theorem all_bounded : ∀ w ∈ blocks.flatten, Bounded w := by
  intro w hw
  obtain ⟨b,hb,h⟩ := List.mem_flatten.mp hw
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bounded8 w h
  · exact bounded12 w h
  · exact bounded18 w h
  · exact bounded24 w h
  · exact bounded32 w h
  · exact bounded42 w h
  · exact bounded52 w h
  · exact bounded64 w h
  · exact bounded80 w h
  · exact bounded98 w h
  · exact bounded120 w h
  · exact bounded150 w h
  · exact bounded204 w h

end FormalChemResearch.PerdewSunFx.Sub120.Samples
