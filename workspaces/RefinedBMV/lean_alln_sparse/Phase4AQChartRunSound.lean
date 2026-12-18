import Phase4AQChartRun
import Phase4ARunSound
namespace RefinedBMV.AllNCubic.Interior

private theorem leaf (s n : Nat) (h : n≤1) :
    (chartWordLeaf s n).packed =
      ((List.range' s n).map fun i => phase4aWordCoefficient (phase4aChartZeroWord i)*
        ((2:ℤ)^44)^phase4aPosition (phase4aChartZeroWord i)).sum := by
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
    simp [chartWordLeaf,phase4aRunWord,Phase4ARun.packed,phase4a_shift_eq,List.range',pow_mul]

theorem chart_run_sound (f s n : Nat) (h : n≤f+1) :
    (chartWordRun f s n).packed =
      ((List.range' s n).map fun i => phase4aWordCoefficient (phase4aChartZeroWord i)*
        ((2:ℤ)^44)^phase4aPosition (phase4aChartZeroWord i)).sum := by
  induction f generalizing s n with
  | zero => exact leaf s n h
  | succ f ih =>
    rw [chartWordRun]
    split
    · exact leaf s n (by omega)
    · rw [Phase4ARun.join_packed,ih _ _ (by omega),ih _ _ (by omega),
        ← List.sum_append,← List.map_append,List.range'_append_1]
      rw [show n/2+(n-n/2)=n by omega]

end RefinedBMV.AllNCubic.Interior
