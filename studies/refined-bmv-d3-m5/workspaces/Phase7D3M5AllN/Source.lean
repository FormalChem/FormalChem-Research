import Poles

namespace RefinedBMV.Phase7H
noncomputable section
set_option maxHeartbeats 1200000

def basisPoint (n t u : ℝ) : Point ℝ :=
  ⟨n, Real.exp (5*t), Real.exp (5*u), Real.exp (n*t), Real.exp (n*u)⟩

def factor (n : ℕ) (r s : ℝ) : ℝ :=
  ((r^5-1)*(r^5*s^5-1)*(r^5*s^5-r^5))^4 * (24 * ((compositions n 5).card : ℝ))

theorem factor_pos (n : ℕ) {r s : ℝ} (hr : 1 < r) (hs : 1 < s) : 0 < factor n r s := by
  have h0 := one_lt_pow₀ hr (by decide : 5 ≠ (0:ℕ))
  have h1 := one_lt_pow₀ hs (by decide : 5 ≠ (0:ℕ))
  have h2 := lt_mul_of_one_lt_right (zero_lt_one.trans h0) h1
  have h3 := sub_pos.mpr h0
  have h4 := sub_pos.mpr (h0.trans h2)
  have h5 := sub_pos.mpr h2
  rw [factor, choose4]
  positivity

private theorem finish (d C k h m p q : ℝ) (hp : p = q) (hk : C*k = 24*h-m*p) :
    d^4 * (24*h) - d^4*m*q = d^4*C*k := by
  rw [mul_assoc (d^4) C, hk, hp]
  ring

variable (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
local notation "Z" => (Point.mk (n:ℝ) (r^5) (s^5) (r^n) (s^n))

include hr hs in
private theorem value014 :
    (Z).w014 = factor n r s * deltaKernel n 5 ![r^5,r^5*s^5,r^5*s^5,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n r (r*s) (r*s) (r*s) (r*s) hr.le (mul_pos hr hs).le (mul_pos hr hs).le (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [mul_pow] at he
  rw [Point.w014, pole12222 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 5)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value023 :
    (Z).w023 = factor n r s * deltaKernel n 5 ![r^5,r^5,r^5*s^5,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n r r (r*s) (r*s) (r*s) hr.le hr.le (mul_pos hr hs).le (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [mul_pow] at he
  rw [Point.w023, pole11222 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 5)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value032 :
    (Z).w032 = factor n r s * deltaKernel n 5 ![r^5,r^5,r^5,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n r r r (r*s) (r*s) hr.le hr.le hr.le (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [mul_pow] at he
  rw [Point.w032, pole11122 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 5)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value041 :
    (Z).w041 = factor n r s * deltaKernel n 5 ![r^5,r^5,r^5,r^5,r^5*s^5] := by
  have he := scaled_kernel n r r r r (r*s) hr.le hr.le hr.le hr.le (mul_pos hr hs).le
  simp only [mul_pow] at he
  rw [Point.w041, pole11112 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 5)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value104 :
    (Z).w104 = factor n r s * deltaKernel n 5 ![1,r^5*s^5,r^5*s^5,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n 1 (r*s) (r*s) (r*s) (r*s) zero_le_one (mul_pos hr hs).le (mul_pos hr hs).le (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w104, pole02222 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 4)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value113 :
    (Z).w113 = factor n r s * deltaKernel n 5 ![1,r^5,r^5*s^5,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n 1 r (r*s) (r*s) (r*s) zero_le_one hr.le (mul_pos hr hs).le (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w113, pole01222 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 4)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value122 :
    (Z).w122 = factor n r s * deltaKernel n 5 ![1,r^5,r^5,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n 1 r r (r*s) (r*s) zero_le_one hr.le hr.le (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w122, pole01122 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 4)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value131 :
    (Z).w131 = factor n r s * deltaKernel n 5 ![1,r^5,r^5,r^5,r^5*s^5] := by
  have he := scaled_kernel n 1 r r r (r*s) zero_le_one hr.le hr.le hr.le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w131, pole01112 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 4)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr in
private theorem value140 :
    (Z).w140 = factor n r s * deltaKernel n 5 ![1,r^5,r^5,r^5,r^5] := by
  have he := scaled_kernel n 1 r r r r zero_le_one hr.le hr.le hr.le hr.le
  simp only [one_pow, mul_pow] at he
  rw [Point.w140, pole01111 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 4)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value203 :
    (Z).w203 = factor n r s * deltaKernel n 5 ![1,1,r^5*s^5,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n 1 1 (r*s) (r*s) (r*s) zero_le_one zero_le_one (mul_pos hr hs).le (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w203, pole00222 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 3)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value212 :
    (Z).w212 = factor n r s * deltaKernel n 5 ![1,1,r^5,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n 1 1 r (r*s) (r*s) zero_le_one zero_le_one hr.le (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w212, pole00122 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 3)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value221 :
    (Z).w221 = factor n r s * deltaKernel n 5 ![1,1,r^5,r^5,r^5*s^5] := by
  have he := scaled_kernel n 1 1 r r (r*s) zero_le_one zero_le_one hr.le hr.le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w221, pole00112 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 3)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr in
private theorem value230 :
    (Z).w230 = factor n r s * deltaKernel n 5 ![1,1,r^5,r^5,r^5] := by
  have he := scaled_kernel n 1 1 r r r zero_le_one zero_le_one hr.le hr.le hr.le
  simp only [one_pow, mul_pow] at he
  rw [Point.w230, pole00111 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 3)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value302 :
    (Z).w302 = factor n r s * deltaKernel n 5 ![1,1,1,r^5*s^5,r^5*s^5] := by
  have he := scaled_kernel n 1 1 1 (r*s) (r*s) zero_le_one zero_le_one zero_le_one (mul_pos hr hs).le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w302, pole00022 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 2)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value311 :
    (Z).w311 = factor n r s * deltaKernel n 5 ![1,1,1,r^5,r^5*s^5] := by
  have he := scaled_kernel n 1 1 1 r (r*s) zero_le_one zero_le_one zero_le_one hr.le (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w311, pole00012 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 2)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr in
private theorem value320 :
    (Z).w320 = factor n r s * deltaKernel n 5 ![1,1,1,r^5,r^5] := by
  have he := scaled_kernel n 1 1 1 r r zero_le_one zero_le_one zero_le_one hr.le hr.le
  simp only [one_pow, mul_pow] at he
  rw [Point.w320, pole00011 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 2)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
private theorem value401 :
    (Z).w401 = factor n r s * deltaKernel n 5 ![1,1,1,1,r^5*s^5] := by
  have he := scaled_kernel n 1 1 1 1 (r*s) zero_le_one zero_le_one zero_le_one zero_le_one (mul_pos hr hs).le
  simp only [one_pow, mul_pow] at he
  rw [Point.w401, pole00002 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 1)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr in
private theorem value410 :
    (Z).w410 = factor n r s * deltaKernel n 5 ![1,1,1,1,r^5] := by
  have he := scaled_kernel n 1 1 1 1 r zero_le_one zero_le_one zero_le_one zero_le_one hr.le
  simp only [one_pow, mul_pow] at he
  rw [Point.w410, pole00001 n (r^5) (s^5) (r^n) (s^n) (pow_right_comm r 5 n) (pow_right_comm s 5 n)]
  unfold factor Point.disc Point.mass
  dsimp only
  rw [mul_assoc _ ((r^n) ^ 1)]
  exact finish _ _ _ _ _ _ _ (by ring) he

include hr hs in
theorem values_eq :
    (Z).values = (slots n (spectrum (r^5) (s^5))).mul (factor n r s) := by
  simp only [Point.values, value014 n hr hs,
    value023 n hr hs,
    value032 n hr hs,
    value041 n hr hs,
    value104 n hr hs,
    value113 n hr hs,
    value122 n hr hs,
    value131 n hr hs,
    value140 n (s := s) hr,
    value203 n hr hs,
    value212 n hr hs,
    value221 n hr hs,
    value230 n (s := s) hr,
    value302 n hr hs,
    value311 n hr hs,
    value320 n (s := s) hr,
    value401 n hr hs,
    value410 n (s := s) hr]
  rfl

theorem basis_values (t u : ℝ) :
    (basisPoint n t u).values =
      (slots n (spectrum (Real.exp (5*t)) (Real.exp (5*u)))).mul
        (factor n (Real.exp t) (Real.exp u)) := by
  have e (a : ℝ) : Real.exp (5*a) = Real.exp a ^ 5 := by
    simpa using Real.exp_nat_mul a 5
  rw [basisPoint, e, e, Real.exp_nat_mul, Real.exp_nat_mul]
  exact values_eq n (Real.exp_pos t) (Real.exp_pos u)

def Cleared (n : ℝ) : Prop :=
  ∀ t u : ℝ, 0 < t → 0 < u →
    ChartRows n (Real.exp (5*t)) (Real.exp (5*u)) (Real.exp (n*u)) (basisPoint n t u).values

theorem strictRows_of_cleared (hn : 1 ≤ n) (h : Cleared n) : StrictRows n := by
  apply strictRows_of_exp
  intro t u ht hu
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hh := rows_of_charts hn' (Real.one_lt_exp_iff.mpr (by positivity : 0 < 5*t))
    (Real.one_lt_exp_iff.mpr (by positivity : 0 < 5*u)) (Real.exp_pos _) (h t u ht hu)
  rw [basis_values] at hh
  exact rows_of_mul (factor_pos n (Real.one_lt_exp_iff.mpr ht) (Real.one_lt_exp_iff.mpr hu)) hh

theorem claims_of_cleared
    (hfront : ∀ k : ℕ, 1 ≤ k → k ≤ 50 → Cleared k)
    (htail : ∀ M : ℝ, 0 ≤ M → Cleared (51 + M)) : QuinticClaims := by
  apply claims_of_strictRows
  intro k hk
  apply strictRows_of_cleared _ hk
  by_cases h : k ≤ 50
  · exact hfront k hk h
  have h51 : (51:ℝ) ≤ k := by exact_mod_cast (show 51 ≤ k by omega)
  simpa only [show (51:ℝ) + (k - 51) = k by ring] using htail ((k:ℝ)-51) (sub_nonneg.mpr h51)

end
end RefinedBMV.Phase7H
