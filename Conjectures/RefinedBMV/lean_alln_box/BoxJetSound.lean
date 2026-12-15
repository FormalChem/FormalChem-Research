import BoxJetCheck
import FactoredSeriesSound

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_integer_jet_pos (p : BoxIntegerJet) (d : ℕ) (hc : p.check d = true)
    {e y : ℝ} (he : InRange 22 e)
    (h : (∑ j ∈ range (d+1), (p.atDegree j:ℝ)*(22*e)^j)-(p.err:ℝ) ≤ y) : 0 < y := by
  apply rounded_jet_pos d (fun j => (p.atDegree j:ℝ)) (fun _ => p.err+1)
    (N := 22) (ε := e) (E := (p.err:ℝ)) (by norm_num) he.1.le he.2 _ _ h
  · intro i hi
    have hi' : i ∈ List.range (d+1) := List.mem_range.mpr (mem_range.mp hi)
    have z := of_decide_eq_true (List.all_eq_true.mp hc i hi')
    simp only [BoxIntegerJet.control,← Nat.choose_eq_fast_choose] at z
    unfold controlNumerator
    have hz := (Int.cast_le (R := ℝ)).2 z
    simpa [Int.cast_sum,Int.cast_mul,apply_ite] using hz
  · intro i hi
    push_cast; linarith

theorem box_integer_sign_pos (p : BoxIntegerJet) (d : ℕ) (hc : p.signCheck d = true)
    {e y : ℝ} (he : InRange 22 e)
    (h : (∑ j ∈ range (d+1), (p.atDegree j:ℝ)*(22*e)^j)-(p.err:ℝ) ≤ y) : 0 < y := by
  rcases Bool.or_eq_true_iff.mp hc with hp | hb
  · have hx : 0 ≤ 22*e := by positivity [he.1]
    have hx' : 22*e ≤ 1 := by linarith [he.2]
    have hlo : ((p.lowerPower d:ℤ):ℝ) ≤ ∑ j ∈ range (d+1), (p.atDegree j:ℝ)*(22*e)^j := by
      rw [BoxIntegerJet.lowerPower,Int.cast_sum]
      apply sum_le_sum
      intro j _
      by_cases hj : j=0
      · simp [hj]
      · simp only [hj,ite_false]
        rcases le_total 0 (p.atDegree j) with hz | hz
        · rw [min_eq_left hz,Int.cast_zero]
          apply mul_nonneg _ (pow_nonneg hx _)
          exact_mod_cast hz
        · rw [min_eq_right hz]
          simpa using mul_le_mul_of_nonpos_left (pow_le_one₀ hx hx' (n := j))
            (by exact_mod_cast hz : (p.atDegree j:ℝ) ≤ 0)
    have H : (p.err:ℝ) < p.lowerPower d := by exact_mod_cast of_decide_eq_true hp
    linarith
  · exact box_integer_jet_pos p d hb he h

end RefinedBMV.AllNCubic.Interior
