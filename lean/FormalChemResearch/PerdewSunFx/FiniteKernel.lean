module

public import FormalChemResearch.PerdewSunFx.Laplace
public import FormalChemResearch.PerdewSunFx.WindowNorm

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset MeasureTheory Real Set Envelope
noncomputable section
set_option maxHeartbeats 1500000

/-- Coefficient of t^(k+1) in the dilated orbital after the exponential is removed. -/
@[expose] def mode (r : Row) (a : ℝ) (k : ℕ) :=
  (∑ j ∈ range 128, if k ≤ j then amplitude r j * multiplier j k else 0) *
    (2*a)^k * a^2

theorem mode_expansion (r : Row) (a t : ℝ) :
    a*orbital r (a*t) =
      (∑ k ∈ range 128, mode r a k * t^(k+1)) * exp (-(a*t)) := by
  rw [orbital,expansion_eval]
  have expand (j : ℕ) (hj : j ∈ range 128) :
      amplitude r j * (basis j).eval (a*t) =
        ∑ k ∈ range 128, (if k ≤ j then amplitude r j * multiplier j k else 0) *
          (2*a*t)^k := by
    rw [basis_eval,mul_sum]
    have h := mem_range.mp hj
    refine (sum_congr (s₂ := range (j+1)) rfl ?_).trans
      (sum_subset (range_mono h) ?_)
    · intro k hk
      rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk)),mul_assoc (2:ℝ) a t]
      ring
    · intro k _ hk
      simp [show ¬k ≤ j by simpa [Nat.lt_succ_iff] using hk]
  rw [sum_congr rfl expand,sum_comm]
  simp_rw [← sum_mul]
  rw [mul_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mode,mul_pow,pow_succ t]
  ring

@[expose] def sineCoefficient (n : ℕ) (w : ℝ) :=
  ((n.factorial:ℂ) / (1-w*Complex.I)^(n+1)).im

@[expose] def pairSeries (r : Row) (a b w : ℝ) :=
  ∑ i ∈ range 128, ∑ j ∈ range 128,
    mode r a i * mode r b j * sineCoefficient (i+j+3) w

theorem integrate_pair (r : Row) {a b : ℝ} (hab : a+b = 1) (w : ℝ) :
    (∫ t in Ioi (0:ℝ), t * (a * orbital r (a*t)) * (b * orbital r (b*t)) * sin (w*t)) =
      pairSeries r a b w := by
  let f := fun i j (t : ℝ) => mode r a i * mode r b j *
    (t^(i+j+3) * exp (-t) * sin (w*t))
  have hi (i j) : IntegrableOn (f i j) (Ioi 0) :=
    (sine_moment w (i+j+3)).1.const_mul _
  have e (t : ℝ) :
      t * (a * orbital r (a*t)) * (b * orbital r (b*t)) * sin (w*t) =
        ∑ i ∈ range 128, ∑ j ∈ range 128, f i j t := by
    rw [mode_expansion,mode_expansion]
    have eq : exp (-t) = exp (-(a*t)) * exp (-(b*t)) := by
      rw [← exp_add,show -(a*t)+-(b*t) = -t by linear_combination -t*hab]
    unfold f
    simp_rw [eq,pow_add]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  unfold pairSeries
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine sum_congr rfl fun j _ => ?_
  unfold f sineCoefficient
  rw [integral_const_mul,(sine_moment w (i+j+3)).2]

theorem row_series (r : Row) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (spectralWindow r).correction y x =
      pairSeries r (y/(x+y)) (x/(x+y)) (6*x*y/(x+y)) := by
  rw [correction_integral r hx hy]
  exact integrate_pair r (by field_simp; ring) _

end
end FormalChemResearch.PerdewSunFx.D128
