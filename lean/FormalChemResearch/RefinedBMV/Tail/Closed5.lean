module

public import FormalChemResearch.RefinedBMV.Tail.Closure
public import FormalChemResearch.RefinedBMV.Tail.Join
public import FormalChemResearch.RefinedBMV.Tail.Band5_0_0
public import FormalChemResearch.RefinedBMV.Tail.Band5_4_0
public import FormalChemResearch.RefinedBMV.Tail.Band5_9_0
public import FormalChemResearch.RefinedBMV.Tail.Band5_14_0
public import FormalChemResearch.RefinedBMV.Tail.Band5_19_0
public import FormalChemResearch.RefinedBMV.Tail.Band5_24_0
public import FormalChemResearch.RefinedBMV.Tail.Band5_29_0

public section
namespace FormalChemResearch.RefinedBMV.Sweep.Unit.Row5
open Newton Radix Clearing
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem bands : Strip rates23 rates21 unit5Row6 unit6Row6 unit7Row6 0 33 := by
  have b0 : Strip rates23 rates21 unit5Row6 unit6Row6 unit7Row6 0 4 := by
    exact join_test (xs := rates23) (ys := rates21) (lo := 0) (n := 4)
      ⟨593,62,1⟩ agree5 agree6 agree7 band_0_0
  have b4 : Strip rates23 rates21 unit5Row6 unit6Row6 unit7Row6 4 9 := by
    exact join_test (xs := rates23) (ys := rates21) (lo := 4) (n := 5)
      ⟨638,67,1⟩ agree5 agree6 agree7 band_4_0
  have b9 : Strip rates23 rates21 unit5Row6 unit6Row6 unit7Row6 9 14 := by
    exact join_test (xs := rates23) (ys := rates21) (lo := 9) (n := 5)
      ⟨683,72,1⟩ agree5 agree6 agree7 band_9_0
  have b14 : Strip rates23 rates21 unit5Row6 unit6Row6 unit7Row6 14 19 := by
    exact join_test (xs := rates23) (ys := rates21) (lo := 14) (n := 5)
      ⟨728,77,1⟩ agree5 agree6 agree7 band_14_0
  have b19 : Strip rates23 rates21 unit5Row6 unit6Row6 unit7Row6 19 24 := by
    exact join_test (xs := rates23) (ys := rates21) (lo := 19) (n := 5)
      ⟨773,82,1⟩ agree5 agree6 agree7 band_19_0
  have b24 : Strip rates23 rates21 unit5Row6 unit6Row6 unit7Row6 24 29 := by
    exact join_test (xs := rates23) (ys := rates21) (lo := 24) (n := 5)
      ⟨818,87,1⟩ agree5 agree6 agree7 band_24_0
  have b29 : Strip rates23 rates21 unit5Row6 unit6Row6 unit7Row6 29 33 := by
    exact join_test (xs := rates23) (ys := rates21) (lo := 29) (n := 4)
      ⟨854,91,1⟩ agree5 agree6 agree7 band_29_0
  exact ((((((b0.join b4).join b9).join b14).join b19).join b24).join b29)

theorem close5 {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 4 5 :=
  chart_sound (xs := rates23) (ys := rates21) unit5Row6_identity
    (by decide +kernel) bands.verified.1 hn

theorem close6 {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 5 5 :=
  chart_sound (xs := rates23) (ys := rates21) unit6Row6_identity
    (by decide +kernel) bands.verified.2.1 hn

theorem close7 {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 6 5 :=
  chart_sound (xs := rates23) (ys := rates21) unit7Row6_identity
    (by decide +kernel) bands.verified.2.2 hn

end FormalChemResearch.RefinedBMV.Sweep.Unit.Row5
