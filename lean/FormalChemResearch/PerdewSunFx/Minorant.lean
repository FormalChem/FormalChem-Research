module

public import FormalChemResearch.PerdewSunFx.Bernstein

public section
namespace FormalChemResearch.PerdewSunFx.Minorant

/-- Homogeneous Bernstein ordinates. The factor 10⁻³⁶ is common to both sides. -/
structure Coeff where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ

/-- Exact restriction to an interval. A,B are the integer barycentric
weights at its left end and C,D those at its right end. -/
@[expose] def restrict (p : Coeff) (A B C D : ℤ) : Coeff :=
  ⟨p.c0*B^5 +
    5*p.c1*A*B^4 +
    10*p.c2*A^2*B^3 +
    10*p.c3*A^3*B^2 +
    5*p.c4*A^4*B +
    p.c5*A^5,
   p.c0*B^4*D +
    4*p.c1*A*B^3*D +
    p.c1*B^4*C +
    6*p.c2*A^2*B^2*D +
    4*p.c2*A*B^3*C +
    4*p.c3*A^3*B*D +
    6*p.c3*A^2*B^2*C +
    p.c4*A^4*D +
    4*p.c4*A^3*B*C +
    p.c5*A^4*C,
   p.c0*B^3*D^2 +
    3*p.c1*A*B^2*D^2 +
    2*p.c1*B^3*C*D +
    3*p.c2*A^2*B*D^2 +
    6*p.c2*A*B^2*C*D +
    p.c2*B^3*C^2 +
    p.c3*A^3*D^2 +
    6*p.c3*A^2*B*C*D +
    3*p.c3*A*B^2*C^2 +
    2*p.c4*A^3*C*D +
    3*p.c4*A^2*B*C^2 +
    p.c5*A^3*C^2,
   p.c0*B^2*D^3 +
    2*p.c1*A*B*D^3 +
    3*p.c1*B^2*C*D^2 +
    p.c2*A^2*D^3 +
    6*p.c2*A*B*C*D^2 +
    3*p.c2*B^2*C^2*D +
    3*p.c3*A^2*C*D^2 +
    6*p.c3*A*B*C^2*D +
    p.c3*B^2*C^3 +
    3*p.c4*A^2*C^2*D +
    2*p.c4*A*B*C^3 +
    p.c5*A^2*C^3,
   p.c0*B*D^4 +
    p.c1*A*D^4 +
    4*p.c1*B*C*D^3 +
    4*p.c2*A*C*D^3 +
    6*p.c2*B*C^2*D^2 +
    6*p.c3*A*C^2*D^2 +
    4*p.c3*B*C^3*D +
    4*p.c4*A*C^3*D +
    p.c4*B*C^4 +
    p.c5*A*C^4,
   p.c0*D^5 +
    5*p.c1*C*D^4 +
    10*p.c2*C^2*D^3 +
    10*p.c3*C^3*D^2 +
    5*p.c4*C^4*D +
    p.c5*C^5⟩

@[expose] noncomputable def value (p : Coeff) (x y : ℝ) : ℝ :=
  p.c0*y^5 + 5*p.c1*x*y^4 + 10*p.c2*x^2*y^3 + 10*p.c3*x^3*y^2 +
  5*p.c4*x^4*y + p.c5*x^5

set_option maxHeartbeats 4000000 in
theorem restrict_value (p : Coeff) (A B C D : ℤ) (x y : ℝ) :
    value (restrict p A B C D) x y = value p (A*y + C*x) (B*y + D*x) := by
  unfold value restrict
  push_cast
  ring

structure Span where
  l : ℕ
  r : ℕ
  poly : Coeff

@[expose] def pull (p : Span) (a b : ℕ) : Coeff :=
  restrict p.poly (a - (p.l:ℤ)) (p.r - (a:ℤ)) (b - (p.l:ℤ)) (p.r - (b:ℤ))

@[expose] def leScaled (p q : Coeff) (m n : ℤ) : Bool :=
  decide (p.c0*m ≤ q.c0*n ∧ p.c1*m ≤ q.c1*n ∧ p.c2*m ≤ q.c2*n ∧
    p.c3*m ≤ q.c3*n ∧ p.c4*m ≤ q.c4*n ∧ p.c5*m ≤ q.c5*n)

theorem scaled_value (p q : Coeff) (m n : ℤ) (h : leScaled p q m n = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    value p x y * m ≤ value q x y * n := by
  unfold leScaled at h
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := of_decide_eq_true h
  have e0 : (p.c0 : ℝ)*m ≤ (q.c0 : ℝ)*n := by exact_mod_cast h0
  have e1 : (p.c1 : ℝ)*m ≤ (q.c1 : ℝ)*n := by exact_mod_cast h1
  have e2 : (p.c2 : ℝ)*m ≤ (q.c2 : ℝ)*n := by exact_mod_cast h2
  have e3 : (p.c3 : ℝ)*m ≤ (q.c3 : ℝ)*n := by exact_mod_cast h3
  have e4 : (p.c4 : ℝ)*m ≤ (q.c4 : ℝ)*n := by exact_mod_cast h4
  have e5 : (p.c5 : ℝ)*m ≤ (q.c5 : ℝ)*n := by exact_mod_cast h5
  unfold value
  linarith only [mul_le_mul_of_nonneg_right e0 (pow_nonneg hy 5),
    mul_le_mul_of_nonneg_right e1 (show 0 ≤ x*y^4 by positivity),
    mul_le_mul_of_nonneg_right e2 (show 0 ≤ x^2*y^3 by positivity),
    mul_le_mul_of_nonneg_right e3 (show 0 ≤ x^3*y^2 by positivity),
    mul_le_mul_of_nonneg_right e4 (show 0 ≤ x^4*y by positivity),
    mul_le_mul_of_nonneg_right e5 (pow_nonneg hx 5)]

@[expose] def check (p q : Span) : Bool :=
  let a := max p.l q.l
  let b := min p.r q.r
  if a > b then true else
    leScaled (pull p a b) (pull q a b) ((q.r - (q.l:ℤ))^5) ((p.r - (p.l:ℤ))^5)

@[expose] noncomputable def evaluate (p : Span) (z : ℝ) :=
  value p.poly (z-p.l) (p.r-z) / (p.r - (p.l:ℝ))^5

private theorem pull_value (p : Span) (a b : ℕ) (z x y : ℝ)
    (he : x+y=1) (hz : z = a*y + b*x) :
    value (pull p a b) x y = value p.poly (z-p.l) (p.r-z) := by
  rw [pull, restrict_value]
  push_cast
  congr 1 <;> nlinarith [congrArg (fun t : ℝ => t * p.l) he,
    congrArg (fun t : ℝ => t * p.r) he]

theorem check_sound (p q : Span) (hp : p.l < p.r) (hq : q.l < q.r)
    (h : check p q = true) (z : ℝ)
    (hz : (max p.l q.l : ℕ) ≤ z) (hu : z ≤ (min p.r q.r : ℕ)) :
    evaluate p z ≤ evaluate q z := by
  let a := max p.l q.l
  let b := min p.r q.r
  change (a:ℝ) ≤ z at hz
  change z ≤ (b:ℝ) at hu
  have hab : a ≤ b := by exact_mod_cast hz.trans hu
  have hw : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y=1 ∧ z = a*y + b*x := by
    rcases hab.eq_or_lt with he|hlt
    · exact ⟨0,1,le_rfl,zero_le_one,by norm_num,by rw [he] at hz ⊢; linarith⟩
    have hd : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hlt)
    refine ⟨(z-a)/(b-a:ℝ),(b-z)/(b-a:ℝ),div_nonneg (sub_nonneg.mpr hz) hd.le,
      div_nonneg (sub_nonneg.mpr hu) hd.le,?_,?_⟩ <;> field_simp <;> ring
  obtain ⟨x,y,hx,hy,he,hz'⟩ := hw
  rw [check] at h
  split at h
  · exact (not_lt.mpr hab (by assumption)).elim
  have hh := scaled_value _ _ _ _ h x y hx hy
  rw [pull_value p a b z x y he hz',pull_value q a b z x y he hz'] at hh
  push_cast at hh
  unfold evaluate
  exact (div_le_div_iff₀ (pow_pos (sub_pos.mpr (by exact_mod_cast hp)) _)
    (pow_pos (sub_pos.mpr (by exact_mod_cast hq)) _)).mpr hh

end FormalChemResearch.PerdewSunFx.Minorant
