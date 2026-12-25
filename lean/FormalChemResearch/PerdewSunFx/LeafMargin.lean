module

public import FormalChemResearch.PerdewSunFx.FixedPoint
public import FormalChemResearch.PerdewSunFx.Candidates

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Minorant Reciprocal Partition
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000

@[expose] def inSpan (p : ℕ) (t : ℝ) :=
  (unpack p).l < t*10^9 ∧ t*10^9 ≤ (unpack p).r

@[expose] def profileValue (p : ℕ) (t : ℝ) :=
  evaluate (unpack p) (t * 10^9) / 10^36

/-- The two terms are evaluated on their own reciprocal intervals.
A verified polynomial may only be used within its certified span. -/
@[expose] def coveredValue (r w : ℝ) (p q : ℕ) : ℝ :=
  let t := (1+r)/w
  let u := (1-r)/w
  u^3*profileValue p t/2 + t^3*profileValue q u/2

theorem pair_payment {a p q : ℕ} (ha : a ∈ addresses)
    (hp : candidates[first a]? = some p) (hq : candidates[second a]? = some q)
    {r w : ℝ} (hr : r ∈ Set.Ico 0 1) (hw : 0 < w)
    (hs : inSpan p ((1+r)/w)) (ht : inSpan q ((1-r)/w)) :
    coveredValue r w p q ≤ payment r w + payment (-r) w := by
  obtain ⟨_,p',q',hp',hq',hl,hu⟩ := profile_pairs ha
  rw [hp] at hp'
  rw [hq] at hq'
  cases hp'
  cases hq'
  have h₀ := div_nonneg (sub_nonneg.mpr hr.2.le) hw.le
  have h₁ := div_nonneg (show 0 ≤ 1+r by linarith [hr.1]) hw.le
  rw [coveredValue,payment,payment,sub_neg_eq_add,← sub_eq_add_neg]
  exact add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hl _ hs.1 hs.2)
      (pow_nonneg h₀ _)) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu _ ht.1 ht.2)
      (pow_nonneg h₁ _)) (by norm_num))

theorem payment_nonnegative {r w : ℝ} (hr : r ∈ Set.Ico 0 1) (hw : 0 < w) :
    0 ≤ payment r w + payment (-r) w := by
  have hn (t : ℝ) : 0 ≤ chart tailCap lastKnot panels t := by
    refine add_nonneg (spline_nonneg ..) (Set.indicator_nonneg ?_ _)
    intro s hs
    have hp := (show 0 ≤ node lastKnot by unfold node; positivity).trans hs.le
    unfold tailCap
    positivity
  rw [payment,payment,sub_neg_eq_add]
  have h₀ := div_nonneg (sub_nonneg.mpr hr.2.le) hw.le
  have h₁ := div_nonneg (show 0 ≤ 1+r by linarith [hr.1]) hw.le
  exact add_nonneg
    (div_nonneg (mul_nonneg (pow_nonneg h₀ _) (hn _)) (by norm_num))
    (div_nonneg (mul_nonneg (pow_nonneg h₁ _) (hn _)) (by norm_num))

inductive Credit (r w : ℝ) : ℝ → Prop where
  | zero : Credit r w 0
  | pair {a p q : ℕ} (ha : a ∈ addresses)
      (hp : candidates[first a]? = some p) (hq : candidates[second a]? = some q)
      (hs : inSpan p ((1+r)/w)) (ht : inSpan q ((1-r)/w)) :
      Credit r w (coveredValue r w p q)

theorem credit_bound {r w c : ℝ} (hr : r ∈ Set.Ico 0 1) (hw : 0 < w)
    (hc : Credit r w c) : c ≤ payment r w + payment (-r) w := by
  cases hc with
  | zero => exact payment_nonnegative hr hw
  | pair ha hp hq hs ht => exact pair_payment ha hp hq hr hw hs ht

/-- Sufficient sign test after the angular and radial rows have been bounded.
The ceiling is defined by integer dot products and two exact shifts. -/
theorem leaf_sign {r w x y c : ℝ} (hr : r ∈ Set.Ico 0 1) (hw : 0 < w)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (bounded : ∀ j < 130, ∀ k < 258, |matrix j k| ≤ 10)
    (a b : ℕ → ℕ → ℤ)
    (ha : ∀ (j : ℕ), j < 130 →
      |Real.cos (2*j*Real.arccos r) - panelValue (a j) x| ≤ radialError)
    (hb : ∀ k < 258, |harmonic (k+1) w - panelValue (b k) y| ≤ frequencyError)
    (hc : Credit r w c)
    (sign : (1-r)*(1+r)*(1 + ceilingAt a b x y - c) ≤ 2*w/3) :
    0 ≤ margin r w := by
  refine le_trans ?_ (score_lower hr hw (direct_ceiling hr hx hy bounded a b ha hb))
  have h := mul_le_mul_of_nonneg_left (credit_bound hr hw hc)
    (mul_nonneg (sub_nonneg.mpr hr.2.le) (show 0 ≤ 1+r by linarith [hr.1]))
  unfold score
  linarith only [h,sign]

end
end FormalChemResearch.PerdewSunFx.D128
