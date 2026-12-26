module

public import FormalChemResearch.RefinedBMV.Tail.Closure
public import FormalChemResearch.RefinedBMV.Tail.Join
public import FormalChemResearch.RefinedBMV.Tail.Band3_0_0
public import FormalChemResearch.RefinedBMV.Tail.Band3_5_0
public import FormalChemResearch.RefinedBMV.Tail.Band3_10_0
public import FormalChemResearch.RefinedBMV.Tail.Band3_15_0
public import FormalChemResearch.RefinedBMV.Tail.Band3_20_0
public import FormalChemResearch.RefinedBMV.Tail.Band3_25_0
public import FormalChemResearch.RefinedBMV.Tail.Band3_30_0
public import FormalChemResearch.RefinedBMV.Tail.Band3_35_0
public import FormalChemResearch.RefinedBMV.Tail.Band3_40_0

public section
namespace FormalChemResearch.RefinedBMV.Sweep.Unit.Row3
open Newton Radix Clearing
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem bands : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 0 43 := by
  have b0 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 0 5 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 0) (n := 5)
      ⟨512,53,1⟩ agree5 agree6 agree7 band_0_0
  have b5 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 5 10 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 5) (n := 5)
      ⟨557,58,1⟩ agree5 agree6 agree7 band_5_0
  have b10 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 10 15 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 10) (n := 5)
      ⟨602,63,1⟩ agree5 agree6 agree7 band_10_0
  have b15 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 15 20 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 15) (n := 5)
      ⟨647,68,1⟩ agree5 agree6 agree7 band_15_0
  have b20 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 20 25 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 20) (n := 5)
      ⟨692,73,1⟩ agree5 agree6 agree7 band_20_0
  have b25 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 25 30 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 25) (n := 5)
      ⟨737,78,1⟩ agree5 agree6 agree7 band_25_0
  have b30 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 30 35 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 30) (n := 5)
      ⟨782,83,1⟩ agree5 agree6 agree7 band_30_0
  have b35 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 35 40 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 35) (n := 5)
      ⟨827,88,1⟩ agree5 agree6 agree7 band_35_0
  have b40 : Strip rates22 rates20 unit5Row4 unit6Row4 unit7Row4 40 43 := by
    exact join_test (xs := rates22) (ys := rates20) (lo := 40) (n := 3)
      ⟨854,91,1⟩ agree5 agree6 agree7 band_40_0
  exact ((((((((b0.join b5).join b10).join b15).join b20).join b25).join b30).join b35).join b40)

theorem close5 {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 4 3 :=
  chart_sound (xs := rates22) (ys := rates20) unit5Row4_identity
    (by decide +kernel) bands.verified.1 hn

theorem close6 {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 5 3 :=
  chart_sound (xs := rates22) (ys := rates20) unit6Row4_identity
    (by decide +kernel) bands.verified.2.1 hn

theorem close7 {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 6 3 :=
  chart_sound (xs := rates22) (ys := rates20) unit7Row4_identity
    (by decide +kernel) bands.verified.2.2 hn

end FormalChemResearch.RefinedBMV.Sweep.Unit.Row3
