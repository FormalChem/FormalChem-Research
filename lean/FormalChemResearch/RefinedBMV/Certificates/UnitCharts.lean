module

public import FormalChemResearch.RefinedBMV.Certificates.First
public import FormalChemResearch.RefinedBMV.Certificates.Unit5
public import FormalChemResearch.RefinedBMV.Certificates.Unit6
public import FormalChemResearch.RefinedBMV.Certificates.Unit7

public section
namespace FormalChemResearch.RefinedBMV.Radix

theorem first_unit_charts {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (ho : Monotone a)
    (g : Gaps) {q : Fin 7} (hq : 4 ≤ q) (i : Fin 6) :
    ChartBound g (quinticWeight a 1) q i := by
  apply first_lift _ ha ho
  intro x y hx hy
  fin_cases q <;> norm_num at hq
  · fin_cases i
    · exact direct_chart unit5Row1_identity unit5Row1_checked hx hy g
    · exact direct_chart unit5Row2_identity unit5Row2_checked hx hy g
    · exact direct_chart unit5Row3_identity unit5Row3_checked hx hy g
    · exact direct_chart unit5Row4_identity unit5Row4_checked hx hy g
    · exact direct_chart unit5Row5_identity unit5Row5_checked hx hy g
    · exact direct_chart unit5Row6_identity unit5Row6_checked hx hy g
  · fin_cases i
    · exact direct_chart unit6Row1_identity unit6Row1_checked hx hy g
    · exact direct_chart unit6Row2_identity unit6Row2_checked hx hy g
    · exact direct_chart unit6Row3_identity unit6Row3_checked hx hy g
    · exact direct_chart unit6Row4_identity unit6Row4_checked hx hy g
    · exact direct_chart unit6Row5_identity unit6Row5_checked hx hy g
    · exact direct_chart unit6Row6_identity unit6Row6_checked hx hy g
  · fin_cases i
    · exact direct_chart unit7Row1_identity unit7Row1_checked hx hy g
    · exact direct_chart unit7Row2_identity unit7Row2_checked hx hy g
    · exact direct_chart unit7Row3_identity unit7Row3_checked hx hy g
    · exact direct_chart unit7Row4_identity unit7Row4_checked hx hy g
    · exact direct_chart unit7Row5_identity unit7Row5_checked hx hy g
    · exact direct_chart unit7Row6_identity unit7Row6_checked hx hy g
end FormalChemResearch.RefinedBMV.Radix
