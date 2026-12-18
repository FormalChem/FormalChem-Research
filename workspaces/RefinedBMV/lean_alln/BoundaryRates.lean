import BoundaryRateOps
import BoundaryTerms
import BoundarySparse
import AllNCubicMoments
import PackedGap

namespace RefinedBMV.AllNCubic

open SparseTerm BoundaryTable

private theorem score_step (xs : List SparseTerm) (f : Powers → ℝ) :
    score (xs.map stepTerm) f = score xs (fun k => f {k with step := k.step+1}) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [score,List.map_cons,List.sum_cons] at *
    rw [ih]; rfl

def rateValue (a u N : ℝ) (k : Powers) := a^k.rate*u^k.step*N^k.eps

private theorem score_diff_value (c : ℤ) (r u E d : ℕ) (a b N : ℝ) :
    score (diffTerms c r u E d) (rateValue a b N) = c*a^r*b^u*N^E*(1-b)^d := by
  induction d with
  | zero => simp [diffTerms,score,rateValue]; ring
  | succ d ih =>
    rw [diffTerms,score_canonical]
    have hadd (xs ys : List SparseTerm) : score (xs++ys) (rateValue a b N) =
        score xs (rateValue a b N)+score ys (rateValue a b N) := by simp [score]
    rw [hadd,scaled,score_scaled,score_step,ih]
    have mulB (xs : List SparseTerm) :
        score xs (fun k => rateValue a b N {k with step := k.step+1}) = b*score xs (rateValue a b N) := by
      induction xs with
      | nil => simp [score]
      | cons x xs ih =>
        simp only [score,List.map_cons,List.sum_cons] at *
        rw [ih,mul_add]
        congr 1
        dsimp [rateValue]; rw [pow_succ]; ring
    rw [mulB,ih,pow_succ]
    norm_num
    ring

theorem expandedRates_value (xs : List SparseTerm) (h : ∀ t ∈ xs, t.pow.eps ≤ t.pow.gap)
    (a b N : ℝ) (hN : 0 < N) :
    score (expandedRates xs) (rateValue a b N) = total xs a b (N*(1-b)) N⁻¹ := by
  rw [expandedRates,score_canonical]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have hadd (ys zs : List SparseTerm) : score (ys++zs) (rateValue a b N) =
        score ys (rateValue a b N)+score zs (rateValue a b N) := by simp [score]
    rw [hadd,expandRate,score_diff_value,ih (fun t ht => h t (by simp [ht]))]
    change _ + _ = x.atPoint a b (N*(1-b)) N⁻¹ + _
    congr 1
    have hle := h x (by simp)
    dsimp [atPoint,monomial]
    rw [mul_pow, inv_pow, pow_sub₀ N hN.ne' hle]
    ring

noncomputable def rateMoment (N A : ℝ) (j : ℕ) (k : Powers) :=
  N^k.eps * (A - (k.rate:ℝ)/3 - (k.step:ℝ)/N)^j

private theorem score_diff_moment (c : ℤ) (r u E d : ℕ) (N A x : ℝ) (j : ℕ) :
    score (diffTerms c r u E d) (fun k => N^k.eps * (A-k.rate/3-((k.step:ℝ)+x)/N)^j) =
      c*N^E * finiteDiff d (fun t => (A-(r:ℝ)/3-t/N)^j) (u+x) := by
  induction d generalizing x with
  | zero => simp [diffTerms,score,finiteDiff]; ring
  | succ d ih =>
    rw [diffTerms,score_canonical]
    have hadd (ys zs : List SparseTerm) (f : Powers → ℝ) : score (ys++zs) f = score ys f+score zs f := by simp [score]
    rw [hadd,scaled,score_scaled,score_step,ih]
    simp only [Nat.cast_add,Nat.cast_one]
    have same (k : Powers) : (k.step:ℝ)+1+x = k.step+(x+1) := by ring
    simp only [same,ih,finiteDiff]
    rw [show (u:ℝ)+x+1 = u+(x+1) by ring]
    norm_num
    ring

theorem expandedRates_moment (xs : List SparseTerm) (N A : ℝ) (j : ℕ) :
    score (expandedRates xs) (rateMoment N A j) = score xs (fun p =>
      N^(p.gap-p.eps) * finiteDiff p.gap (fun t => (A-(p.rate:ℝ)/3-t/N)^j) p.step) := by
  rw [expandedRates,score_canonical]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons]
    have hadd (ys zs : List SparseTerm) (f : Powers → ℝ) : score (ys++zs) f = score ys f+score zs f := by simp [score]
    rw [hadd,ih,expandRate]
    change _ + _ = _ * _ + _
    congr 1
    unfold rateMoment
    simpa only [rateMoment,add_zero,mul_assoc] using
      score_diff_moment x.coeff x.pow.rate x.pow.step (x.pow.gap-x.pow.eps) x.pow.gap N A 0 j

end RefinedBMV.AllNCubic
