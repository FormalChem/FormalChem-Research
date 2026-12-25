module

public import FormalChemResearch.PerdewSunFx.MatrixGroup0

public import FormalChemResearch.PerdewSunFx.MatrixGroup1
public import FormalChemResearch.PerdewSunFx.MatrixGroup2
public import FormalChemResearch.PerdewSunFx.PackedIdentity
public import FormalChemResearch.PerdewSunFx.Contraction

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

theorem decode_eq {j : ℕ} (hj : j < 130) (k : ℕ) :
    decodeColumn (aggregate slabs128 k 255) j = rounded j k := by
  rw [slabs_checked,← gram_cache,decodeColumn,fast_spec,lane_numerator hj]
  split <;> simp [rounded]

private theorem block_checked {start count k : ℕ} (ok : evaluateColumns start count = true)
    (hl : start ≤ k) (hh : k < start+count) : testColumn k = true := by
  have h := List.all_eq_true.mp ok (k-start) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hl] at h
  exact h

theorem column_checked {k : ℕ} (hk : k < 258) : testColumn k = true := by
  by_cases h : k < 32
  · exact block_checked matrix_first (by omega) (by omega)
  by_cases h₁ : k < 70
  · exact block_checked matrix_block0 (by omega) (by omega)
  by_cases h₂ : k < 108
  · exact block_checked matrix_block1 (by omega) (by omega)
  by_cases h₃ : k < 146
  · exact block_checked matrix_block2 (by omega) (by omega)
  by_cases h₄ : k < 184
  · exact block_checked matrix_block3 (by omega) (by omega)
  by_cases h₅ : k < 222
  · exact block_checked matrix_block4 (by omega) (by omega)
  exact block_checked matrix_block5 (by omega) (by omega)

theorem matrix_read {j k : ℕ} (hj : j < 130) (hk : k < 258) :
    (storedColumn k)[j]? = some (rounded j k) := by
  have h := column_checked hk
  simp only [testColumn,Bool.and_eq_true,beq_iff_eq] at h
  have hl : j < (List.range 130).length := by simpa
  rw [← h.1,integerColumn,List.getElem?_map,List.getElem?_eq_getElem hl,
    List.getElem_range,Option.map_some,decode_eq hj]

theorem matrix_bound (j : ℕ) (hj : j < 130) (k : ℕ) (hk : k < 258) :
    |matrix j k| ≤ 10 := by
  have h := column_checked hk
  rw [testColumn,Bool.and_eq_true] at h
  have he := List.all_eq_true.mp h.2 _ (List.mem_of_getElem? (matrix_read hj hk))
  simp only [decide_eq_true_eq] at he
  have he' : ((rounded j k).natAbs:ℝ) ≤ 10*2^56 := by exact_mod_cast he
  rw [matrix,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^56),div_le_iff₀ (by positivity)]
  simpa using he'

end FormalChemResearch.PerdewSunFx.D128
