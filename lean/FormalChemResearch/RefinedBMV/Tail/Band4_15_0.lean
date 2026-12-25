module

public import FormalChemResearch.RefinedBMV.Tail.Row4

public section
namespace FormalChemResearch.RefinedBMV.Sweep.Unit.Row4
open Newton Radix

set_option maxHeartbeats 150000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem band_15_0 :
    ((List.range 5).all fun a => (List.range 53).all fun b =>
      let f : Format := ⟨737,78,1⟩
      let xs := rates22.take (15+a)
      let ys := rates21.take (0+b)
      verify5 f xs ys && verify6 f xs ys && verify7 f xs ys) = true := by
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Unit.Row4
