import BoundaryTailProof
import BoundaryPrefixSound
import BoundaryRateChecks
import BoundaryExpansion

namespace RefinedBMV.AllNCubic
open SparseTerm BoundaryTable Finset
noncomputable section

private theorem bucket_score (xs : List SparseTerm) (f : Powers → ℝ) :
    ∑ i ∈ range 16, score (bucket i xs) f = score xs f := by
  induction xs with
  | nil => simp [bucket,score]
  | cons x xs ih =>
    have h (i : ℕ) : score (bucket i (x::xs)) f =
        (if x.pow.rate%16 = i then (x.coeff:ℝ)*f x.pow else 0) + score (bucket i xs) f := by
      by_cases he : x.pow.rate%16 = i <;> simp [score,bucket,he]
    simp only [h,sum_add_distrib,ih,sum_ite_eq,mem_range,Nat.mod_lt _ (by decide +kernel : 0 < 16),ite_true]
    rfl

private theorem rates_split (xs : List SparseTerm) (f : Powers → ℝ) :
    ∑ i ∈ range 16, score (expandedRates (bucket i xs)) f = score (expandedRates xs) f := by
  simp only [expandedRates,score_canonical]
  have hadd (a b : List SparseTerm) : score (a++b) f = score a f + score b f := by simp [score]
  induction xs with
  | nil => simp [bucket,score]
  | cons x xs ih =>
    have h (i : ℕ) : score ((bucket i (x::xs)).flatMap expandRate) f =
        (if x.pow.rate%16 = i then score (expandRate x) f else 0) +
        score ((bucket i xs).flatMap expandRate) f := by
      by_cases he : x.pow.rate%16 = i <;> simp [bucket,he,hadd]
    simp only [h,sum_add_distrib,ih,sum_ite_eq,mem_range,Nat.mod_lt _ (by decide +kernel : 0 < 16),
      ite_true,List.flatMap_cons,hadd]

private theorem bucket_checked (i : ℕ) (hi : i < 16) :
    expandedRates (bucket i squareTerms) = bucket i rateTerms := by
  interval_cases i
  · exact expanded_bucket0
  · exact expanded_bucket1
  · exact expanded_bucket2
  · exact expanded_bucket3
  · exact expanded_bucket4
  · exact expanded_bucket5
  · exact expanded_bucket6
  · exact expanded_bucket7
  · exact expanded_bucket8
  · exact expanded_bucket9
  · exact expanded_bucket10
  · exact expanded_bucket11
  · exact expanded_bucket12
  · exact expanded_bucket13
  · exact expanded_bucket14
  · exact expanded_bucket15

theorem rate_table_eq (f : Powers → ℝ) : score rateTerms f = score (expandedRates squareTerms) f := by
  rw [← rates_split,← bucket_score rateTerms]
  apply sum_congr rfl
  intro i hi
  rw [bucket_checked i (mem_range.mp hi)]

private def ratesAt (N w : ℝ) (p : Powers) := N^p.eps * Real.exp ((-(p.rate:ℝ)/3-(p.step:ℝ)/N)*w)

theorem uniform_rates_identity (N w : ℝ) (hN : 0 < N) :
    score rateTerms (ratesAt N w) = 20736 * uniformBoundarySquare N⁻¹ (inv_pos.mpr hN) w := by
  have h (p : Powers) : ratesAt N w p = rateValue (aVar w) (uVar N⁻¹ w) N p := by
    unfold ratesAt rateValue aVar uVar
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_comm (N^p.eps)]
    congr 2; ring
  rw [show ratesAt N w = _ from funext h, rate_table_eq, expandedRates_value _ squareTerms_degrees _ _ _ hN]
  convert uniformBoundarySquare_expansion N⁻¹ w (inv_pos.mpr hN) using 2
  simp [gapL,uVar,div_eq_mul_inv,mul_comm]

private theorem moments_sum (xs : List SparseTerm) (N A w : ℝ) :
    HasSum (fun k : ℕ => score xs (rateMoment N A k) / k.factorial * w^k)
      (Real.exp (A*w) * score xs (ratesAt N w)) := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    let r := -(x.pow.rate:ℝ)/3-(x.pow.step:ℝ)/N
    have he : HasSum (fun k : ℕ => ((A+r)*w)^k/k.factorial) (Real.exp ((A+r)*w)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    have H := (he.mul_left ((x.coeff:ℝ)*N^x.pow.eps)).add ih
    convert H using 1
    · funext k
      simp only [score,List.map_cons,List.sum_cons,mul_pow,rateMoment,r]
      ring
    · simp only [score,List.map_cons,List.sum_cons,ratesAt,add_mul,Real.exp_add]
      dsimp [r]
      ring

attribute [local irreducible] score

theorem uniform_boundary_of_prefix
    (hc : ∀ k < 400, prefixRow k = true) (n : ℝ) (hn : 36 ≤ n) (w : ℝ) (hw : 0 < w) :
    0 < uniformBoundarySquare n⁻¹ (inv_pos.mpr (by linarith)) w := by
  have hn' : 0 < n := by linarith
  have htail (k : ℕ) (hk : 400 ≤ k) : 0 < score rateTerms (rateMoment n 21 k) := by
    rw [rate_table_eq]
    exact boundary_tail_strict n hn k hk
  have hpos : 0 < score rateTerms (ratesAt n w) := by
    refine taylor_pos (y := score rateTerms (ratesAt n w)) (a := fun k => score rateTerms (rateMoment n 21 k)/k.factorial)
      (A := 21) hw (moments_sum rateTerms n 21 w) ?_ ?_
    · intro k
      refine div_nonneg ?_ (by positivity)
      by_cases hk : k < 400
      · exact prefixRow_sound k (hc k hk) n hn (fun t ht => by
          have := List.all_eq_true.mp rate_guards t ht
          simpa using this)
      · exact (htail k (by omega)).le
    · exact ⟨400,div_pos (htail 400 le_rfl) (by positivity)⟩
  rw [uniform_rates_identity _ _ hn'] at hpos
  exact pos_of_mul_pos_right hpos (by norm_num)

end
end RefinedBMV.AllNCubic
