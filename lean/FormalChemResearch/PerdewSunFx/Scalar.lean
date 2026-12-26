module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace FormalChemResearch.PerdewSunFx

noncomputable section

private def eighthSum (x : ℝ) := (1 + 28*x + 70*x^2 + 28*x^3 + x^4) / 128

private def residual (x h : ℝ) :=
  (h^3 - eighthSum x)^3 - 27 * ((x-1)^8 / 2^16) * h^3

private def slack (d : ℝ) := if d ≤ 0 then -d^2/20 else d^2/40

private def bound (x : ℝ) := (1 + 2*x + slack (x-1)) / 3

set_option maxHeartbeats 2000000 in
private theorem residual_nonneg (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 3) :
    0 ≤ residual x (bound x) := by
  unfold bound slack
  split
  · have hy : 0 ≤ 1-x := by linarith
    have eq : residual x ((1 + 2*x + -(x-1)^2/20)/3) =
      (x-1)^6 / 161243136000000000 * (
        5971968000000*x^12 + 82612224000000*x^11*(1-x) + 439150188600000*x^10*(1-x)^2 +
        1276404248000000*x^9*(1-x)^3 + 2323041218370000*x^8*(1-x)^4 +
        2823629624640000*x^7*(1-x)^5 + 2363153470929750*x^6*(1-x)^6 +
        1374683919151500*x^5*(1-x)^7 + 551568599489025*x^4*(1-x)^8 +
        148657691256900*x^3*(1-x)^9 + 25483479491340*x^2*(1-x)^10 +
        2484693463320*x*(1-x)^11 + 103475631589*(1-x)^12) := by
      unfold residual eighthSum
      ring
    rw [eq]
    positivity
  · have hz : 0 ≤ x-1 := by linarith
    have hy : 0 ≤ 3-x := by linarith
    have eq : residual x ((1 + 2*x + (x-1)^2/40)/3) =
      (x-1)^6 / (5038848000000000 * 2^12) * (
        3818432944499*(x-1)^12 + 230879497530600*(x-1)^11*(3-x) +
        1843146333367380*(x-1)^10*(3-x)^2 + 6972476781463500*(x-1)^9*(3-x)^3 +
        15849975456425475*(x-1)^8*(3-x)^4 + 23832185746027500*(x-1)^7*(3-x)^5 +
        24789786047076750*(x-1)^6*(3-x)^6 + 18160143033600000*(x-1)^5*(3-x)^7 +
        9353598101482500*(x-1)^4*(3-x)^8 + 3315255963250000*(x-1)^3*(3-x)^9 +
        769341718575000*(x-1)^2*(3-x)^10 + 105131520000000*(x-1)*(3-x)^11 +
        6406452000000*(3-x)^12) := by
      unfold residual eighthSum
      ring
    rw [eq]
    positivity

private theorem cube_comparison (p q h : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : (3*p*q*h)^3 ≤ (h^3 - (p^3 + q^3))^3) : p + q ≤ h := by
  have h₁ := (show Odd 3 by decide).strictMono_pow.le_iff_le.mp hc
  by_contra! hs
  have ht : 0 < (p+q)^2 + (p+q)*h + h^2 - 3*p*q := by
    nlinarith [sq_nonneg (p-q), sq_pos_of_pos (hh.trans_lt hs)]
  nlinarith only [mul_pos (sub_pos.mpr hs) ht, h₁]

private theorem power_cube (z : ℝ) : (|z| ^ (8/3 : ℝ))^3 = z^8 := by
  rw [← Real.rpow_mul_natCast (abs_nonneg z)]
  norm_num
  exact (show Even 8 by decide).pow_abs z

private def pairPower (t : ℝ) := |1+t| ^ (8/3 : ℝ) + |1-t| ^ (8/3 : ℝ)

private theorem pair_bound (t : ℝ) (ht : t^2 ≤ 3) :
    pairPower t ≤ bound (t^2) * (4 : ℝ)^(4/3 : ℝ) := by
  let k := (4 : ℝ)^(4/3 : ℝ)
  have hk : 0 < k := by unfold k; positivity
  have hkc : k^3 = 256 := by
    unfold k
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hb : 0 ≤ bound (t^2) := by
    unfold bound slack
    split
    · nlinarith [sq_nonneg t, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t)
        (show t^2 - 1 ≤ 0 by assumption)]
    · positivity
  rw [← div_le_iff₀ hk, pairPower, add_div]
  apply cube_comparison _ _ _ hb (by positivity) (by positivity)
  have h := residual_nonneg (t^2) (sq_nonneg _) ht
  unfold residual eighthSum at h
  rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, hkc, power_cube, power_cube]
  linarith only [h]

private theorem slack_sum (a b c : ℝ) (h : a+b+c = 0) :
    slack a + slack b + slack c ≤ 0 := by
  have hc : c = -a-b := by linarith
  rw [hc]
  unfold slack
  split_ifs <;> nlinarith [sq_nonneg (a-b), sq_nonneg (2*a+b), sq_nonneg (a+2*b)]

theorem scalarS54 (s : Fin 3 → ℝ) (hs : ∑ i, s i ^ 2 = 1) :
    (∑ i, (|1 + Real.sqrt 3 * s i| ^ (8/3 : ℝ) +
      |1 - Real.sqrt 3 * s i| ^ (8/3 : ℝ))) ≤ 3 * (4 : ℝ) ^ (4/3 : ℝ) := by
  let t := fun i => Real.sqrt 3 * s i
  have h : ∑ i, t i ^ 2 = 3 := by
    simp only [t, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← Finset.mul_sum, hs,
      mul_one]
  have he (i : Fin 3) : t i ^ 2 ≤ 3 :=
    (Finset.single_le_sum (f := fun i => t i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans_eq h
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => pair_bound (t i) (he i))).trans ?_
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Fin.sum_univ_three] at h ⊢
  have hsl := slack_sum (t 0^2-1) (t 1^2-1) (t 2^2-1) (by linarith)
  unfold bound
  linarith

end
end FormalChemResearch.PerdewSunFx
