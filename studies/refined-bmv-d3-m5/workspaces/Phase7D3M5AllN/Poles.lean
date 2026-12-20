import Spectrum
import Polynomials

namespace RefinedBMV.Phase7H
noncomputable section
set_option maxHeartbeats 3500000

private theorem choose2 (n : ℕ) : 24 * (Nat.choose (n+4) 2 : ℝ) = 12 * (n+3 : ℝ) * (n+4) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose (n+4) 2)
  simp [Nat.descFactorial, Nat.factorial] at h
  linarith

private theorem choose3 (n : ℕ) :
    24 * (Nat.choose (n+4) 3 : ℝ) = 4 * (n+2 : ℝ) * (n+3) * (n+4) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose (n+4) 3)
  simp [Nat.descFactorial, Nat.factorial] at h
  linarith

variable (n : ℕ) (b c x y : ℝ)
local notation "Q" => (Point.mk (n : ℝ) b c x y)
local notation "D" => ((b-1)*(b*c-1)*(b*c-b))

private theorem diff_step (i : ℕ) (a d m h l r : ℝ)
    (e : a*h = l-r) (hd : d = m*a) :
    d^(i+1)*(24*h) = m*(d^i*(24*l)-d^i*(24*r)) := by
  rw [pow_succ, hd]
  linear_combination 24 * (m*a)^i * m * e

theorem pole0 (_hb : b^n = x^5) (_hc : c^n = y^5) :
    (Q).d0 = D^0 * (24 * homog (n+4) ![1]) := by
  have he : homog (n+4) ![1] = (Nat.choose (n+4) 0 : ℝ) * (1)^(n+4) := by
    exact homog_const (n+4) (1) (by decide : 1 ≤ 1)
  rw [he, ← mul_assoc 24]
  simp [Point.d0, Point.disc]

theorem pole1 (hb : b^n = x^5) (_hc : c^n = y^5) :
    (Q).d1 = D^0 * (24 * homog (n+4) ![b]) := by
  have he : homog (n+4) ![b] = (Nat.choose (n+4) 0 : ℝ) * (b)^(n+4) := by
    exact homog_const (n+4) (b) (by decide : 1 ≤ 1)
  rw [he, ← mul_assoc 24]
  rw [pow_add, hb]
  simp [Point.d1, Point.disc]
  ring

theorem pole2 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d2 = D^0 * (24 * homog (n+4) ![b*c]) := by
  have he : homog (n+4) ![b*c] = (Nat.choose (n+4) 0 : ℝ) * (b*c)^(n+4) := by
    exact homog_const (n+4) (b*c) (by decide : 1 ≤ 1)
  rw [he, ← mul_assoc 24]
  rw [pow_add, mul_pow b c n, hb, hc]
  simp [Point.d2, Point.disc]
  ring

theorem pole00 (_hb : b^n = x^5) (_hc : c^n = y^5) :
    (Q).d00 = D^1 * (24 * homog (n+3) ![1,1]) := by
  have he : homog (n+3) ![1,1] = (Nat.choose (n+4) 1 : ℝ) * (1)^(n+3) := by
    exact homog_const (n+3) (1) (by decide : 1 ≤ 2)
  rw [he, ← mul_assoc 24]
  simp [Point.d00, Point.disc]
  ring

theorem pole01 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d01 = D^1 * (24 * homog (n+3) ![1,b]) := by
  have he : (b-1) * homog (n+3) ![1,b] = homog (n+4) ![b] - homog (n+4) ![1] :=
    homog_diff (n+3) ![1,b] 0 1
  rw [Point.d01, pole1 n b c x y hb hc, pole0 n b c x y hb hc]
  exact (diff_step 0 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole02 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d02 = D^1 * (24 * homog (n+3) ![1,b*c]) := by
  have he : (b*c-1) * homog (n+3) ![1,b*c] = homog (n+4) ![b*c] - homog (n+4) ![1] :=
    homog_diff (n+3) ![1,b*c] 0 1
  rw [Point.d02, pole2 n b c x y hb hc, pole0 n b c x y hb hc]
  exact (diff_step 0 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole11 (hb : b^n = x^5) (_hc : c^n = y^5) :
    (Q).d11 = D^1 * (24 * homog (n+3) ![b,b]) := by
  have he : homog (n+3) ![b,b] = (Nat.choose (n+4) 1 : ℝ) * (b)^(n+3) := by
    exact homog_const (n+3) (b) (by decide : 1 ≤ 2)
  rw [he, ← mul_assoc 24]
  rw [pow_add, hb]
  simp [Point.d11, Point.disc]
  ring

theorem pole12 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d12 = D^1 * (24 * homog (n+3) ![b,b*c]) := by
  have he : (b*c-b) * homog (n+3) ![b,b*c] = homog (n+4) ![b*c] - homog (n+4) ![b] :=
    homog_diff (n+3) ![b,b*c] 0 1
  rw [Point.d12, pole2 n b c x y hb hc, pole1 n b c x y hb hc]
  exact (diff_step 0 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole22 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d22 = D^1 * (24 * homog (n+3) ![b*c,b*c]) := by
  have he : homog (n+3) ![b*c,b*c] = (Nat.choose (n+4) 1 : ℝ) * (b*c)^(n+3) := by
    exact homog_const (n+3) (b*c) (by decide : 1 ≤ 2)
  rw [he, ← mul_assoc 24]
  rw [pow_add, mul_pow b c n, hb, hc]
  simp [Point.d22, Point.disc]
  ring

theorem pole000 (_hb : b^n = x^5) (_hc : c^n = y^5) :
    (Q).d000 = D^2 * (24 * homog (n+2) ![1,1,1]) := by
  have he : homog (n+2) ![1,1,1] = (Nat.choose (n+4) 2 : ℝ) * (1)^(n+2) := by
    exact homog_const (n+2) (1) (by decide : 1 ≤ 3)
  rw [he, ← mul_assoc 24]
  rw [choose2]
  simp [Point.d000, Point.disc]
  ring

theorem pole001 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d001 = D^2 * (24 * homog (n+2) ![1,1,b]) := by
  have he : (b-1) * homog (n+2) ![1,1,b] = homog (n+3) ![1,b] - homog (n+3) ![1,1] :=
    homog_diff (n+2) ![1,1,b] 0 2
  rw [Point.d001, pole01 n b c x y hb hc, pole00 n b c x y hb hc]
  exact (diff_step 1 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole002 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d002 = D^2 * (24 * homog (n+2) ![1,1,b*c]) := by
  have he : (b*c-1) * homog (n+2) ![1,1,b*c] = homog (n+3) ![1,b*c] - homog (n+3) ![1,1] :=
    homog_diff (n+2) ![1,1,b*c] 0 2
  rw [Point.d002, pole02 n b c x y hb hc, pole00 n b c x y hb hc]
  exact (diff_step 1 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole011 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d011 = D^2 * (24 * homog (n+2) ![1,b,b]) := by
  have he : (b-1) * homog (n+2) ![1,b,b] = homog (n+3) ![b,b] - homog (n+3) ![1,b] :=
    homog_diff (n+2) ![1,b,b] 0 2
  rw [Point.d011, pole11 n b c x y hb hc, pole01 n b c x y hb hc]
  exact (diff_step 1 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole012 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d012 = D^2 * (24 * homog (n+2) ![1,b,b*c]) := by
  have he : (b*c-1) * homog (n+2) ![1,b,b*c] = homog (n+3) ![b,b*c] - homog (n+3) ![1,b] :=
    homog_diff (n+2) ![1,b,b*c] 0 2
  rw [Point.d012, pole12 n b c x y hb hc, pole01 n b c x y hb hc]
  exact (diff_step 1 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole022 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d022 = D^2 * (24 * homog (n+2) ![1,b*c,b*c]) := by
  have he : (b*c-1) * homog (n+2) ![1,b*c,b*c] = homog (n+3) ![b*c,b*c] - homog (n+3) ![1,b*c] :=
    homog_diff (n+2) ![1,b*c,b*c] 0 2
  rw [Point.d022, pole22 n b c x y hb hc, pole02 n b c x y hb hc]
  exact (diff_step 1 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole111 (hb : b^n = x^5) (_hc : c^n = y^5) :
    (Q).d111 = D^2 * (24 * homog (n+2) ![b,b,b]) := by
  have he : homog (n+2) ![b,b,b] = (Nat.choose (n+4) 2 : ℝ) * (b)^(n+2) := by
    exact homog_const (n+2) (b) (by decide : 1 ≤ 3)
  rw [he, ← mul_assoc 24]
  rw [choose2]
  rw [pow_add, hb]
  simp [Point.d111, Point.disc]
  ring

theorem pole112 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d112 = D^2 * (24 * homog (n+2) ![b,b,b*c]) := by
  have he : (b*c-b) * homog (n+2) ![b,b,b*c] = homog (n+3) ![b,b*c] - homog (n+3) ![b,b] :=
    homog_diff (n+2) ![b,b,b*c] 0 2
  rw [Point.d112, pole12 n b c x y hb hc, pole11 n b c x y hb hc]
  exact (diff_step 1 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole122 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d122 = D^2 * (24 * homog (n+2) ![b,b*c,b*c]) := by
  have he : (b*c-b) * homog (n+2) ![b,b*c,b*c] = homog (n+3) ![b*c,b*c] - homog (n+3) ![b,b*c] :=
    homog_diff (n+2) ![b,b*c,b*c] 0 2
  rw [Point.d122, pole22 n b c x y hb hc, pole12 n b c x y hb hc]
  exact (diff_step 1 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d222 = D^2 * (24 * homog (n+2) ![b*c,b*c,b*c]) := by
  have he : homog (n+2) ![b*c,b*c,b*c] = (Nat.choose (n+4) 2 : ℝ) * (b*c)^(n+2) := by
    exact homog_const (n+2) (b*c) (by decide : 1 ≤ 3)
  rw [he, ← mul_assoc 24]
  rw [choose2]
  rw [pow_add, mul_pow b c n, hb, hc]
  simp [Point.d222, Point.disc]
  ring

theorem pole0000 (_hb : b^n = x^5) (_hc : c^n = y^5) :
    (Q).d0000 = D^3 * (24 * homog (n+1) ![1,1,1,1]) := by
  have he : homog (n+1) ![1,1,1,1] = (Nat.choose (n+4) 3 : ℝ) * (1)^(n+1) := by
    exact homog_const (n+1) (1) (by decide : 1 ≤ 4)
  rw [he, ← mul_assoc 24]
  rw [choose3]
  simp [Point.d0000, Point.disc]
  ring

theorem pole0001 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0001 = D^3 * (24 * homog (n+1) ![1,1,1,b]) := by
  have he : (b-1) * homog (n+1) ![1,1,1,b] = homog (n+2) ![1,1,b] - homog (n+2) ![1,1,1] :=
    homog_diff (n+1) ![1,1,1,b] 0 3
  rw [Point.d0001, pole001 n b c x y hb hc, pole000 n b c x y hb hc]
  exact (diff_step 2 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole0002 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0002 = D^3 * (24 * homog (n+1) ![1,1,1,b*c]) := by
  have he : (b*c-1) * homog (n+1) ![1,1,1,b*c] = homog (n+2) ![1,1,b*c] - homog (n+2) ![1,1,1] :=
    homog_diff (n+1) ![1,1,1,b*c] 0 3
  rw [Point.d0002, pole002 n b c x y hb hc, pole000 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole0011 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0011 = D^3 * (24 * homog (n+1) ![1,1,b,b]) := by
  have he : (b-1) * homog (n+1) ![1,1,b,b] = homog (n+2) ![1,b,b] - homog (n+2) ![1,1,b] :=
    homog_diff (n+1) ![1,1,b,b] 0 3
  rw [Point.d0011, pole011 n b c x y hb hc, pole001 n b c x y hb hc]
  exact (diff_step 2 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole0012 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0012 = D^3 * (24 * homog (n+1) ![1,1,b,b*c]) := by
  have he : (b*c-1) * homog (n+1) ![1,1,b,b*c] = homog (n+2) ![1,b,b*c] - homog (n+2) ![1,1,b] :=
    homog_diff (n+1) ![1,1,b,b*c] 0 3
  rw [Point.d0012, pole012 n b c x y hb hc, pole001 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole0022 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0022 = D^3 * (24 * homog (n+1) ![1,1,b*c,b*c]) := by
  have he : (b*c-1) * homog (n+1) ![1,1,b*c,b*c] = homog (n+2) ![1,b*c,b*c] - homog (n+2) ![1,1,b*c] :=
    homog_diff (n+1) ![1,1,b*c,b*c] 0 3
  rw [Point.d0022, pole022 n b c x y hb hc, pole002 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole0111 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0111 = D^3 * (24 * homog (n+1) ![1,b,b,b]) := by
  have he : (b-1) * homog (n+1) ![1,b,b,b] = homog (n+2) ![b,b,b] - homog (n+2) ![1,b,b] :=
    homog_diff (n+1) ![1,b,b,b] 0 3
  rw [Point.d0111, pole111 n b c x y hb hc, pole011 n b c x y hb hc]
  exact (diff_step 2 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole0112 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0112 = D^3 * (24 * homog (n+1) ![1,b,b,b*c]) := by
  have he : (b*c-1) * homog (n+1) ![1,b,b,b*c] = homog (n+2) ![b,b,b*c] - homog (n+2) ![1,b,b] :=
    homog_diff (n+1) ![1,b,b,b*c] 0 3
  rw [Point.d0112, pole112 n b c x y hb hc, pole011 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole0122 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0122 = D^3 * (24 * homog (n+1) ![1,b,b*c,b*c]) := by
  have he : (b*c-1) * homog (n+1) ![1,b,b*c,b*c] = homog (n+2) ![b,b*c,b*c] - homog (n+2) ![1,b,b*c] :=
    homog_diff (n+1) ![1,b,b*c,b*c] 0 3
  rw [Point.d0122, pole122 n b c x y hb hc, pole012 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole0222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d0222 = D^3 * (24 * homog (n+1) ![1,b*c,b*c,b*c]) := by
  have he : (b*c-1) * homog (n+1) ![1,b*c,b*c,b*c] = homog (n+2) ![b*c,b*c,b*c] - homog (n+2) ![1,b*c,b*c] :=
    homog_diff (n+1) ![1,b*c,b*c,b*c] 0 3
  rw [Point.d0222, pole222 n b c x y hb hc, pole022 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole1111 (hb : b^n = x^5) (_hc : c^n = y^5) :
    (Q).d1111 = D^3 * (24 * homog (n+1) ![b,b,b,b]) := by
  have he : homog (n+1) ![b,b,b,b] = (Nat.choose (n+4) 3 : ℝ) * (b)^(n+1) := by
    exact homog_const (n+1) (b) (by decide : 1 ≤ 4)
  rw [he, ← mul_assoc 24]
  rw [choose3]
  rw [pow_add, hb]
  simp [Point.d1111, Point.disc]
  ring

theorem pole1112 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d1112 = D^3 * (24 * homog (n+1) ![b,b,b,b*c]) := by
  have he : (b*c-b) * homog (n+1) ![b,b,b,b*c] = homog (n+2) ![b,b,b*c] - homog (n+2) ![b,b,b] :=
    homog_diff (n+1) ![b,b,b,b*c] 0 3
  rw [Point.d1112, pole112 n b c x y hb hc, pole111 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole1122 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d1122 = D^3 * (24 * homog (n+1) ![b,b,b*c,b*c]) := by
  have he : (b*c-b) * homog (n+1) ![b,b,b*c,b*c] = homog (n+2) ![b,b*c,b*c] - homog (n+2) ![b,b,b*c] :=
    homog_diff (n+1) ![b,b,b*c,b*c] 0 3
  rw [Point.d1122, pole122 n b c x y hb hc, pole112 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole1222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d1222 = D^3 * (24 * homog (n+1) ![b,b*c,b*c,b*c]) := by
  have he : (b*c-b) * homog (n+1) ![b,b*c,b*c,b*c] = homog (n+2) ![b*c,b*c,b*c] - homog (n+2) ![b,b*c,b*c] :=
    homog_diff (n+1) ![b,b*c,b*c,b*c] 0 3
  rw [Point.d1222, pole222 n b c x y hb hc, pole122 n b c x y hb hc]
  exact (diff_step 2 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole2222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d2222 = D^3 * (24 * homog (n+1) ![b*c,b*c,b*c,b*c]) := by
  have he : homog (n+1) ![b*c,b*c,b*c,b*c] = (Nat.choose (n+4) 3 : ℝ) * (b*c)^(n+1) := by
    exact homog_const (n+1) (b*c) (by decide : 1 ≤ 4)
  rw [he, ← mul_assoc 24]
  rw [choose3]
  rw [pow_add, mul_pow b c n, hb, hc]
  simp [Point.d2222, Point.disc]
  ring

theorem pole00001 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00001 = D^4 * (24 * homog n ![1,1,1,1,b]) := by
  have he : (b-1) * homog n ![1,1,1,1,b] = homog (n+1) ![1,1,1,b] - homog (n+1) ![1,1,1,1] :=
    homog_diff n ![1,1,1,1,b] 0 4
  rw [Point.d00001, pole0001 n b c x y hb hc, pole0000 n b c x y hb hc]
  exact (diff_step 3 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole00002 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00002 = D^4 * (24 * homog n ![1,1,1,1,b*c]) := by
  have he : (b*c-1) * homog n ![1,1,1,1,b*c] = homog (n+1) ![1,1,1,b*c] - homog (n+1) ![1,1,1,1] :=
    homog_diff n ![1,1,1,1,b*c] 0 4
  rw [Point.d00002, pole0002 n b c x y hb hc, pole0000 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole00011 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00011 = D^4 * (24 * homog n ![1,1,1,b,b]) := by
  have he : (b-1) * homog n ![1,1,1,b,b] = homog (n+1) ![1,1,b,b] - homog (n+1) ![1,1,1,b] :=
    homog_diff n ![1,1,1,b,b] 0 4
  rw [Point.d00011, pole0011 n b c x y hb hc, pole0001 n b c x y hb hc]
  exact (diff_step 3 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole00012 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00012 = D^4 * (24 * homog n ![1,1,1,b,b*c]) := by
  have he : (b*c-1) * homog n ![1,1,1,b,b*c] = homog (n+1) ![1,1,b,b*c] - homog (n+1) ![1,1,1,b] :=
    homog_diff n ![1,1,1,b,b*c] 0 4
  rw [Point.d00012, pole0012 n b c x y hb hc, pole0001 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole00022 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00022 = D^4 * (24 * homog n ![1,1,1,b*c,b*c]) := by
  have he : (b*c-1) * homog n ![1,1,1,b*c,b*c] = homog (n+1) ![1,1,b*c,b*c] - homog (n+1) ![1,1,1,b*c] :=
    homog_diff n ![1,1,1,b*c,b*c] 0 4
  rw [Point.d00022, pole0022 n b c x y hb hc, pole0002 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole00111 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00111 = D^4 * (24 * homog n ![1,1,b,b,b]) := by
  have he : (b-1) * homog n ![1,1,b,b,b] = homog (n+1) ![1,b,b,b] - homog (n+1) ![1,1,b,b] :=
    homog_diff n ![1,1,b,b,b] 0 4
  rw [Point.d00111, pole0111 n b c x y hb hc, pole0011 n b c x y hb hc]
  exact (diff_step 3 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole00112 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00112 = D^4 * (24 * homog n ![1,1,b,b,b*c]) := by
  have he : (b*c-1) * homog n ![1,1,b,b,b*c] = homog (n+1) ![1,b,b,b*c] - homog (n+1) ![1,1,b,b] :=
    homog_diff n ![1,1,b,b,b*c] 0 4
  rw [Point.d00112, pole0112 n b c x y hb hc, pole0011 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole00122 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00122 = D^4 * (24 * homog n ![1,1,b,b*c,b*c]) := by
  have he : (b*c-1) * homog n ![1,1,b,b*c,b*c] = homog (n+1) ![1,b,b*c,b*c] - homog (n+1) ![1,1,b,b*c] :=
    homog_diff n ![1,1,b,b*c,b*c] 0 4
  rw [Point.d00122, pole0122 n b c x y hb hc, pole0012 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole00222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d00222 = D^4 * (24 * homog n ![1,1,b*c,b*c,b*c]) := by
  have he : (b*c-1) * homog n ![1,1,b*c,b*c,b*c] = homog (n+1) ![1,b*c,b*c,b*c] - homog (n+1) ![1,1,b*c,b*c] :=
    homog_diff n ![1,1,b*c,b*c,b*c] 0 4
  rw [Point.d00222, pole0222 n b c x y hb hc, pole0022 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole01111 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d01111 = D^4 * (24 * homog n ![1,b,b,b,b]) := by
  have he : (b-1) * homog n ![1,b,b,b,b] = homog (n+1) ![b,b,b,b] - homog (n+1) ![1,b,b,b] :=
    homog_diff n ![1,b,b,b,b] 0 4
  rw [Point.d01111, pole1111 n b c x y hb hc, pole0111 n b c x y hb hc]
  exact (diff_step 3 _ D ((b*c-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole01112 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d01112 = D^4 * (24 * homog n ![1,b,b,b,b*c]) := by
  have he : (b*c-1) * homog n ![1,b,b,b,b*c] = homog (n+1) ![b,b,b,b*c] - homog (n+1) ![1,b,b,b] :=
    homog_diff n ![1,b,b,b,b*c] 0 4
  rw [Point.d01112, pole1112 n b c x y hb hc, pole0111 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole01122 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d01122 = D^4 * (24 * homog n ![1,b,b,b*c,b*c]) := by
  have he : (b*c-1) * homog n ![1,b,b,b*c,b*c] = homog (n+1) ![b,b,b*c,b*c] - homog (n+1) ![1,b,b,b*c] :=
    homog_diff n ![1,b,b,b*c,b*c] 0 4
  rw [Point.d01122, pole1122 n b c x y hb hc, pole0112 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole01222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d01222 = D^4 * (24 * homog n ![1,b,b*c,b*c,b*c]) := by
  have he : (b*c-1) * homog n ![1,b,b*c,b*c,b*c] = homog (n+1) ![b,b*c,b*c,b*c] - homog (n+1) ![1,b,b*c,b*c] :=
    homog_diff n ![1,b,b*c,b*c,b*c] 0 4
  rw [Point.d01222, pole1222 n b c x y hb hc, pole0122 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole02222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d02222 = D^4 * (24 * homog n ![1,b*c,b*c,b*c,b*c]) := by
  have he : (b*c-1) * homog n ![1,b*c,b*c,b*c,b*c] = homog (n+1) ![b*c,b*c,b*c,b*c] - homog (n+1) ![1,b*c,b*c,b*c] :=
    homog_diff n ![1,b*c,b*c,b*c,b*c] 0 4
  rw [Point.d02222, pole2222 n b c x y hb hc, pole0222 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-b)) _ _ _ he (by ring)).symm

theorem pole11112 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d11112 = D^4 * (24 * homog n ![b,b,b,b,b*c]) := by
  have he : (b*c-b) * homog n ![b,b,b,b,b*c] = homog (n+1) ![b,b,b,b*c] - homog (n+1) ![b,b,b,b] :=
    homog_diff n ![b,b,b,b,b*c] 0 4
  rw [Point.d11112, pole1112 n b c x y hb hc, pole1111 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole11122 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d11122 = D^4 * (24 * homog n ![b,b,b,b*c,b*c]) := by
  have he : (b*c-b) * homog n ![b,b,b,b*c,b*c] = homog (n+1) ![b,b,b*c,b*c] - homog (n+1) ![b,b,b,b*c] :=
    homog_diff n ![b,b,b,b*c,b*c] 0 4
  rw [Point.d11122, pole1122 n b c x y hb hc, pole1112 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole11222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d11222 = D^4 * (24 * homog n ![b,b,b*c,b*c,b*c]) := by
  have he : (b*c-b) * homog n ![b,b,b*c,b*c,b*c] = homog (n+1) ![b,b*c,b*c,b*c] - homog (n+1) ![b,b,b*c,b*c] :=
    homog_diff n ![b,b,b*c,b*c,b*c] 0 4
  rw [Point.d11222, pole1222 n b c x y hb hc, pole1122 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

theorem pole12222 (hb : b^n = x^5) (hc : c^n = y^5) :
    (Q).d12222 = D^4 * (24 * homog n ![b,b*c,b*c,b*c,b*c]) := by
  have he : (b*c-b) * homog n ![b,b*c,b*c,b*c,b*c] = homog (n+1) ![b*c,b*c,b*c,b*c] - homog (n+1) ![b,b*c,b*c,b*c] :=
    homog_diff n ![b,b*c,b*c,b*c,b*c] 0 4
  rw [Point.d12222, pole2222 n b c x y hb hc, pole1222 n b c x y hb hc]
  exact (diff_step 3 _ D ((b-1)*(b*c-1)) _ _ _ he (by ring)).symm

end
end RefinedBMV.Phase7H
