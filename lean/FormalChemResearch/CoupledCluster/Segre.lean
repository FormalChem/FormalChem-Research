module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Segre
open PowerSeries Finset

def line : PowerSeries ℤ := 1 + 2 * X
def simple : PowerSeries ℤ := invOfUnit (1 + X) 1
def sigma (r : ℕ) : PowerSeries ℤ := X * simple * (2 * X * invOfUnit line 1)^r
def delta (s : PowerSeries ℤ) (k : ℕ) : ℤ :=
  2^k - ∑ j ∈ range (k+1), (k.choose j : ℤ) * 2^(k-j) * coeff j s

theorem transform (s : PowerSeries ℤ) (k : ℕ) :
    delta s k = 2^k - coeff k (s * line^k) := by
  unfold delta line
  rw [add_pow, Finset.mul_sum, map_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [one_pow, one_mul, mul_pow, ← mul_assoc, coeff_mul_natCast, ← mul_assoc,
    coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self h]
  rw [← Nat.cast_ofNat (R := PowerSeries ℤ) (n := 2), ← Nat.cast_pow, coeff_mul_natCast, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem top (k n : ℕ) (h : k ≤ n) :
    coeff n (line^k) = if n = k then 2^k else 0 := by
  induction k generalizing n with
  | zero => simp [coeff_one]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ, show line^k * line = line^k + 2 * (line^k * X) by unfold line; ring,
        map_add, coeff_ofNat_mul, coeff_succ_mul_X, ih _ (by omega), ih _ (by omega)]
      simp [show n+1 ≠ k by omega, pow_succ]
      split <;> ring

private theorem base (k : ℕ) : coeff k (simple * line^k) = 1 := by
  have hi : simple * (1 + X) = 1 := invOfUnit_mul _ _ (by simp)
  induction k with
  | zero => simp [simple, constantCoeff_invOfUnit]
  | succ k ih =>
    have he : simple * line^(k+1) = line^k + (simple * line^k)*X := by
      calc
        _ = (simple * (1 + X)) * line^k + (simple * line^k)*X := by
          rw [pow_succ]; unfold line; ring
        _ = _ := by rw [hi, one_mul]
    rw [he, map_add, coeff_succ_mul_X, ih, top k _ (by omega), ite_eq_right (by omega), zero_add]

theorem delta_sigma (r k : ℕ) : delta (sigma r) k = 2^(min k r) := by
  induction r generalizing k with
  | zero =>
    have hi : 1 - sigma 0 = simple := by
      have h : simple * (1 + X) = 1 := invOfUnit_mul _ _ (by simp)
      simp only [sigma, pow_zero, mul_one]
      linear_combination -h
    have h := base k
    rw [← hi, sub_mul, one_mul, map_sub, top k k le_rfl, ite_eq_left rfl] at h
    simpa only [transform, Nat.min_zero, pow_zero] using h
  | succ r ih =>
    cases k with
    | zero => simp [transform, sigma]
    | succ k =>
      have hi : invOfUnit line 1 * line = 1 := invOfUnit_mul _ _ (by simp [line])
      have e : sigma (r+1) * line^(k+1) = 2 * ((sigma r * line^k) * X) := by
        calc
          _ = 2 * ((sigma r * line^k) * X) * (invOfUnit line 1 * line) := by
            unfold sigma; rw [pow_succ, pow_succ]; ring
          _ = _ := by rw [hi, mul_one]
      have h := ih k
      rw [transform] at h
      rw [transform, e, coeff_ofNat_mul, coeff_succ_mul_X, Nat.succ_min_succ, pow_succ,
        pow_succ]
      linarith

theorem total {r m : ℕ} (h : r ≤ m) :
    ∑ k ∈ range (m+1), delta (sigma r) k = ((m : ℤ)-r+2)*2^r-1 := by
  simp_rw [delta_sigma]
  induction m, h using Nat.le_induction with
  | base =>
    have e : ∀ n : ℕ, ∑ k ∈ range n, (2 : ℤ)^k = 2^n-1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
    rw [sum_congr (s₂ := range (r+1)) (g := fun k => (2 : ℤ)^k) rfl
      (fun k hk => by rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]), e, pow_succ]
    ring
  | succ m hm ih =>
    rw [sum_range_succ, ih, min_eq_right (by omega), Nat.cast_succ]
    ring

theorem z411_sum :
    ∑ k ∈ range 127, delta (sigma 35) k = 93*2^35-1 ∧
    (93:ℤ)*2^35-1 = 3195455668223 := by
  rw [total (m := 126) (by decide)]
  norm_num

theorem z412_sum :
    ∑ k ∈ range 169, delta (sigma 70) k = 118059162071741130342399 := by
  rw [total (m := 168) (by decide)]
  norm_num

end FormalChemResearch.CoupledCluster.Segre
