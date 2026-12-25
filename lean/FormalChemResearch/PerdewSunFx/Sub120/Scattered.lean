module

public import FormalChemResearch.PerdewSunFx.Sub120.CornerData

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem check_scattered : combine (fun x => 128*x.1 + x.2) 14 (atoms data) = scattered := by decide +kernel

theorem scattered_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2^33 * G a b = total (fun ij => Si (min (ij.1*a) (ij.2*b))) scattered := by
  rw [← check_scattered,total_combine]
  exact endpoint_expansion ha hb

end FormalChemResearch.PerdewSunFx.Sub120
