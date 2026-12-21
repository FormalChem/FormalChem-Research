import Stage8Universal.D512.Analytic.ProfileDigits

noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
variable {m n : ℕ} {z w A B : ℤ} {f g : ℝ → ℝ → ℝ}

theorem Represents.scale (h : Represents m n z A f) (c : ℤ) :
    Represents m n (c*z) (|c| *A) (fun x y => (c:ℝ)*f x y) := by
  simpa only [Nat.zero_add] using (constant c).mul h

theorem horiz (l r : ℤ) :
    Represents 1 0 (l+r*X) (|l|+|r|) (fun x _ => (1-x)*l+x*r) := by
  have hh := (mono (m := 1) (n := 0) 0 0 (by decide +kernel) le_rfl l).add
    (mono 1 0 le_rfl le_rfl r)
  simpa [φ,mul_comm] using hh

theorem vert (l r : ℤ) :
    Represents 0 1 (l+r*Y) (|l|+|r|) (fun _ y => (1-y)*l+y*r) := by
  have hh := (mono (m := 0) (n := 1) 0 0 le_rfl (by decide +kernel) l).add
    (mono 0 1 le_rfl le_rfl r)
  simpa [φ,mul_comm] using hh

theorem oneX : Represents 1 0 E 2 (fun _ _ => 1) := by
  simpa only [E,Int.cast_one,mul_one,one_mul,sub_add_cancel,abs_one,one_add_one_eq_two]
    using horiz 1 1

theorem oneY : Represents 0 1 F 2 (fun _ _ => 1) := by
  simpa only [F,Int.cast_one,mul_one,one_mul,sub_add_cancel,abs_one,one_add_one_eq_two]
    using vert 1 1

def P (p : PieceData) (x y : ℝ) :=
  p.a*y^5 + 5*p.b*x*y^4 + 10*p.c*x^2*y^3 + 10*p.d*x^3*y^2 +
    5*p.e*x^4*y + p.f*x^5

def realPoly (p : PieceData) (n d : ℝ) := P p (n-p.l*d) (p.r*d-n)

theorem controls {p : PieceData} (h : bounded p = true) :
    p.l < p.r ∧ p.r ≤ T ∧ |p.a| ≤ 2^112 ∧ |p.b| ≤ 2^112 ∧ |p.c| ≤ 2^112 ∧
    |p.d| ≤ 2^112 ∧ |p.e| ≤ 2^112 ∧ |p.f| ≤ 2^112 := by
  rw [bounded,decide_eq_true_eq] at h
  simp only [← Int.natCast_natAbs]
  exact_mod_cast h

theorem range53 {p : PieceData} (h : bounded p = true) :
    (p.l:ℤ) ≤ 2^53 ∧ (p.r:ℤ) ≤ 2^53 := by
  have h₁ := (controls h).1
  have h₂ := (controls h).2.1
  have : T ≤ 2^53 := by decide +kernel
  omega

theorem denom_bounds {p : PieceData} (h : bounded p = true) :
    0 < denom p ∧ |denom p| ≤ 2^265 := by
  have h₁ := (controls h).1
  have h₂ := (range53 h).2
  have ht : (0:ℤ) < (p.r:ℤ)-p.l := by omega
  unfold denom
  refine ⟨by positivity,?_⟩
  rw [abs_pow,abs_of_pos ht]
  exact (pow_le_pow_left₀ ht.le (by omega : (p.r:ℤ)-p.l ≤ 2^53) 5).trans (by norm_num)

theorem terms {p : PieceData} (hp : bounded p = true)
    (hx : Represents m n z (2^136) f) (hy : Represents m n w (2^136) g) :
    Represents (m*5) (n*5)
      (p.a*w^5+5*p.b*z*w^4+10*p.c*z^2*w^3+10*p.d*z^3*w^2+5*p.e*z^4*w+p.f*z^5)
      (2^797) (fun x y => P p (f x y) (g x y)) := by
  obtain ⟨_,_,ha,hb,hc,hd,he,hf⟩ := controls hp
  have ht (i j : ℕ) (h : i+j=5) (a k : ℤ) (ha : |a| ≤ 2^112) (hk : 0 ≤ k) :
      Represents (m*5) (n*5) (k*a*z^i*w^j) (k*2^112*(2^136)^5)
        (fun x y => (k:ℝ)*a*(f x y)^i*(g x y)^j) := by
    have u := (((hx.pow i).mul (hy.pow j)).scale (k*a))
    rw [← Nat.mul_add,← Nat.mul_add,h,← pow_add,h,abs_mul,abs_of_nonneg hk] at u
    simpa only [Int.cast_mul,mul_assoc] using u.relax
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hk) (by positivity))
  have h := (((((ht 0 5 rfl p.a 1 ha (by decide +kernel)).add
    (ht 1 4 rfl p.b 5 hb (by decide +kernel))).add
    (ht 2 3 rfl p.c 10 hc (by decide +kernel))).add
    (ht 3 2 rfl p.d 10 hd (by decide +kernel))).add
    (ht 4 1 rfl p.e 5 he (by decide +kernel))).add
    (ht 5 0 rfl p.f 1 hf (by decide +kernel))
  simpa only [P,Int.cast_one,Int.cast_ofNat,pow_zero,pow_one,one_mul,mul_one] using
    h.relax (B := 2^797) (by decide +kernel)

theorem polynomial {p : PieceData} (hp : bounded p = true)
    (hx : Represents m n z (2^113) f) (hy : Represents m n w (2^82) g) :
    Represents (m*5) (n*5) (poly p z w) (2^797) (fun x y => realPoly p (f x y) (g x y)) := by
  have h (u : ℕ) (hu : (u:ℤ) ≤ 2^53) : |(u:ℤ)| *2^82 ≤ 2^135 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (u:ℤ))]
    omega
  have a := hx.sub ((hy.scale p.l).relax (h _ (range53 hp).1))
  have b := ((hy.scale p.r).relax (h _ (range53 hp).2)).sub hx
  simpa only [poly,realPoly,Int.cast_natCast] using
    terms hp (a.relax (by decide +kernel)) (b.relax (by decide +kernel))

end Stage8Universal.D512.Candidate
