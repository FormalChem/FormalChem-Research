module

public import FormalChemResearch.PerdewSunFx.TailEstimate

public import FormalChemResearch.PerdewSunFx.TailMass
public import FormalChemResearch.PerdewSunFx.TailFloor
public import FormalChemResearch.PerdewSunFx.TailGeometry
public import FormalChemResearch.PerdewSunFx.MatrixBound

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Partition

private theorem total_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
    simp

theorem frequency_mass : weightTotal rounded ≤ 250000*2^56 := by
  have h := mass_checked
  rw [total_sum] at h
  refine le_trans (le_of_eq ?_) h
  unfold weightTotal
  refine sum_congr rfl fun k hk => ?_
  have e : storedColumn k = (List.range 130).map fun j => rounded j k := by
    apply List.ext_getElem?; intro j
    by_cases hj : j < 130
    · have ht : j < (List.range 130).length := by simpa
      rw [matrix_read hj (mem_range.mp hk),List.getElem?_map,List.getElem?_eq_getElem ht,
        List.getElem_range]
      rfl
    · simp [storedColumn,List.getElem?_eq_none (by simpa using hj : (List.range 130).length ≤ j)]
  rw [columnMass,e,List.map_map,total_sum]
  rfl

theorem low_frequency_paid {inv : Bool} {b : Box} (h : Leaf inv 1 b) : Paid inv b := by
  obtain ⟨rfl,hv⟩ := tail_width h
  intro r u hi hr hu
  simp only [Bool.false_eq_true,↓reduceIte]
  intro hcap
  have hs := hi.2.2.2.trans hv
  have hc := short_payment hr hu.1 hs hcap
  refine le_trans ?_ (score_lower hr hu.1 (small_series frequency_mass hr hu.1 hs))
  unfold score
  exact add_nonneg (by have := hu.1; positivity)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) (by linarith [hr.1])) (by linarith))

end FormalChemResearch.PerdewSunFx.D128
