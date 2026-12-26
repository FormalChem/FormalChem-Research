module

public import FormalChemResearch.MullerQ2Atomic.Helium

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

private theorem ceil_max {x : ℝ} {n : ℕ} (h : 57397 ≤ (n : ℝ)) (p : n ≠ 0)
    (l : (↑(n-1) : ℝ) < x) (r : x ≤ n) : ⌈max 57397 x⌉₊ = n :=
  (Nat.ceil_eq_iff p).2 ⟨l.trans_le (le_max_right _ _), max_le h r⟩

theorem cutoff_three_quarters : cutoff (3/4) = 298243 := by
  have c : coeff (3/4) = 270000 := by
    unfold coeff
    rw [show (3/4:ℝ)/(1-3/4) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [cutoff, ite_eq_right (by norm_num : (3/4:ℝ) ≠ 1), c,
    show (decay (3/4))⁻¹ = 1/2 by norm_num [decay], ← Real.sqrt_eq_rpow]
  apply ceil_max (by norm_num) (by norm_num)
  · apply Real.lt_sqrt_of_sq_lt
    norm_num [gain]
  · rw [Real.sqrt_le_iff]
    norm_num [gain]

theorem cutoff_two_thirds : cutoff (2/3) = 1561785796 := by
  have c : coeff (2/3) = 128000/27 := by
    unfold coeff
    rw [show (2/3:ℝ)/(1-2/3) = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [cutoff, ite_eq_right (by norm_num : (2/3:ℝ) ≠ 1), c,
    show (decay (2/3))⁻¹ = 1 by norm_num [decay], Real.rpow_one]
  apply ceil_max <;> norm_num [gain]

theorem cutoff_three_fifths : cutoff (3/5) = 48010279012118003 := by
  have c : (coeff (3/5))^2 = 4*48^3 := by
    unfold coeff
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 80*(3/5)),
      show (3/5:ℝ)/(1-3/5)*↑(2:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [cutoff, ite_eq_right (by norm_num : (3/5:ℝ) ≠ 1),
    show (decay (3/5))⁻¹ = ↑(2:ℕ) by norm_num [decay], Real.rpow_natCast,
    div_pow,mul_pow,c]
  apply ceil_max <;> norm_num [gain]

theorem cutoff_one : cutoff 1 = 57397 := by simp [cutoff]

theorem power_gap_nat {a : ℝ} (ha : 1/2 < a) (hb : a ≤ 1) (n : ℕ)
    (hn : cutoff a ≤ n) (m : HeLike n) :
    (if a = 1 then 392/43046721 else 784/129140163) ≤
      (m.power a).bottom - m.exactStates.bottom :=
  power_functional_sharp_threshold_general m ha hb (by exact_mod_cast hn)

end FormalChemResearch.MullerQ2Atomic
