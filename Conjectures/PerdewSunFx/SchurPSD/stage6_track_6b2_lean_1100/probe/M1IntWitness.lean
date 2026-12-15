import PerdewSunSchurPSD.M1MellinCertDataAPI

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
open MeasureTheory Set
open PerdewSunSchurPSD
namespace PerdewSunSchurPSD6Cert.HermiteTaylor
open MellinInterval

/- Directional derivatives along a line in the positive quadrant. -/
def Rel (f : ℝ → ℝ) (x k : ℝ) : Prop := HasDerivAt f (f x * k) x

variable {f g : ℝ → ℝ} {x a b : ℝ}

theorem Rel.const (x c : ℝ) : Rel (fun _ => c) x 0 := by
  simpa [Rel] using hasDerivAt_const x c

theorem Rel.mul (h : Rel f x a) (k : Rel g x b) : Rel (fun s => f s * g s) x (a+b) := by
  unfold Rel at *
  convert! h.mul k using 1
  ring

theorem Rel.div (h : Rel f x a) (k : Rel g x b) (hg : g x ≠ 0) :
    Rel (fun s => f s / g s) x (a-b) := by
  unfold Rel at *
  convert! h.div k hg using 1
  field_simp

theorem Rel.pow (h : Rel f x a) (n : ℕ) : Rel (fun s => (f s)^n) x (n*a) := by
  induction n with
  | zero => simpa using Rel.const x 1
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul h

theorem Rel.rpow (h : Rel f x a) (c : ℝ) (hf : 0 < f x) :
    Rel (fun s => (f s)^c) x (c*a) := by
  unfold Rel at *
  convert! h.rpow_const (p := c) (.inl hf.ne') using 1
  rw [Real.rpow_sub hf,Real.rpow_one]
  field_simp

theorem Rel.decay (h : Rel f x a) : Rel (fun s => Real.exp (-f s)) x (-(f x)*a) := by
  unfold Rel at *
  convert! h.neg.exp using 1
  simp only [Pi.neg_apply]
  ring

structure Rate where
  A : ℝ
  B : ℝ
  C : ℝ
  ha : 0 ≤ A
  hb : 0 ≤ B
  hd : 0 < A+B
  hc : 0 < C

namespace Rate
variable (r : Rate)
def den (t : ℝ) := r.A+r.B*t^2
def w (t : ℝ) := r.B*t^2/r.den t
def v (t : ℝ) := r.A/r.den t
def rate (t : ℝ) := r.C*t^2/r.den t
def z (t u : ℝ) := r.rate t*u^2

theorem den_pos {t : ℝ} (ht : 0 < t) : 0 < r.den t := by
  rcases r.ha.eq_or_lt with h | h
  · have : 0 < r.B := by linarith [r.hd]
    exact add_pos_of_nonneg_of_pos r.ha (by positivity)
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg r.hb (sq_nonneg _))

theorem sum_one {t : ℝ} (ht : 0 < t) : r.v t + r.w t = 1 := by
  unfold v w
  rw [← add_div]
  exact div_self (r.den_pos ht).ne'

theorem rate_pos {t : ℝ} (ht : 0 < t) : 0 < r.rate t :=
  div_pos (mul_pos r.hc (pow_pos ht 2)) (r.den_pos ht)

theorem den_rel (h : Rel f x a) (hf : 0 < f x) :
    Rel (fun s => r.den (f s)) x (2*r.w (f x)*a) := by
  have h₁ := (Rel.const x r.B).mul (h.pow 2)
  unfold Rel at *
  convert! h₁.const_add r.A using 1
  simp only [Nat.cast_ofNat]
  unfold w
  have := r.den_pos hf
  field_simp
  ring

theorem rate_rel (h : Rel f x a) (hf : 0 < f x) :
    Rel (fun s => r.rate (f s)) x (2*r.v (f x)*a) := by
  have d := ((Rel.const x r.C).mul (h.pow 2)).div (r.den_rel h hf) (r.den_pos hf).ne'
  rw [show r.v (f x) = 1-r.w (f x) by linarith [r.sum_one hf]]
  convert! d using 1
  push_cast
  ring

theorem w_rel (h : Rel f x a) (hf : 0 < f x) :
    Rel (fun s => r.w (f s)) x (2*r.v (f x)*a) := by
  have d := ((Rel.const x r.B).mul (h.pow 2)).div (r.den_rel h hf) (r.den_pos hf).ne'
  rw [show r.v (f x) = 1-r.w (f x) by linarith [r.sum_one hf]]
  convert! d using 1
  push_cast
  ring

theorem v_rel (h : Rel f x a) (hf : 0 < f x) :
    Rel (fun s => r.v (f s)) x (-(2*r.w (f x)*a)) := by
  simpa only [zero_sub,v] using
    (Rel.const x r.A).div (r.den_rel h hf) (r.den_pos hf).ne'

/-- Monomial in the homogeneous width basis. i and j record the derivative orders. -/
def atom (k l m i j : ℕ) (t u : ℝ) :=
  u * (r.rate t / Real.pi) ^ (3/2:ℝ) * r.w t^k * r.v t^l *
    r.z t u^m * Real.exp (-r.z t u) / t^i / u^j

def dt (k l m i : ℕ) (t u : ℝ) :=
  (3+2*(m:ℝ)+2*k-i)*r.v t + (-2*(l:ℝ)-i)*r.w t - 2*r.z t u*r.v t

def du (m j : ℕ) (t u : ℝ) := 1+2*(m:ℝ)-j-2*r.z t u

theorem atom_rel (k l m i j : ℕ) (h : Rel f x a) (h' : Rel g x b)
    (hf : 0 < f x) (hg : 0 < g x) :
    Rel (fun s => r.atom k l m i j (f s) (g s)) x
      (r.dt k l m i (f x) (g x)*a + r.du m j (f x) (g x)*b) := by
  have hs := r.rate_rel h hf
  have hz := hs.mul (h'.pow 2)
  have hp := (hs.div (Rel.const x Real.pi) Real.pi_pos.ne').rpow (3/2)
    (div_pos (r.rate_pos hf) Real.pi_pos)
  have hm := (((((h'.mul hp).mul ((r.w_rel h hf).pow k)).mul ((r.v_rel h hf).pow l)).mul
    (hz.pow m)).mul hz.decay)
  have hd := (hm.div (h.pow i) (pow_pos hf i).ne').div (h'.pow j) (pow_pos hg j).ne'
  convert! hd using 1
  unfold dt du z
  push_cast
  linear_combination -(i:ℝ)*a*(r.sum_one hf)

end Rate

/-- No dependence on an upper bound of four for the Laguerre degree.
Above 128 the monomials are already decreasing through order seven. -/
theorem clip_joint {z : ℝ} {j : ℕ} (hz : 128 ≤ z) (hj : j ≤ 7) :
    z^j*Real.exp (-z) ≤ 128^j*R 1024 := by
  have hj' : (j:ℝ) ≤ 7 := by exact_mod_cast hj
  have h := joint_antitone (by norm_num : (0:ℝ)<128) (by linarith : (j:ℝ) ≤ 128) hz
  have he := joint_tail (le_refl 128) 0 (by decide)
  simp only [pow_zero,one_mul] at he
  exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem exp_step {a : ℝ} (ha : 0 ≤ a) :
    1-a ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ 1-a+a^2 := by
  constructor
  · linarith [Real.add_one_le_exp (-a)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hn : 0 ≤ 1-a+a^2 := by nlinarith [sq_nonneg (a-1/2)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) hn,
    show 0 ≤ a^3 by positivity]

/-- Integral of the derivative of the moving Taylor polynomial along a segment. -/
theorem quadratic_error (f₀ f₁ f₂ f₃ : ℝ → ℝ) (M : ℝ)
    (h₀ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f₀ (f₁ s) s)
    (h₁ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (h₂ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, f₃ s ≤ M) :
    f₀ 1 ≤ f₀ 0 + f₁ 0 + f₂ 0 / 2 + M / 6 := by
  let G : ℝ → ℝ := fun s =>
    -(f₀ s + (1-s)*f₁ s + (1-s)^2*f₂ s/2 + M*(1-s)^3/6)
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt G ((1-s)^2 * (M-f₃ s)/2) s := by
    have ht := (hasDerivAt_id' s).const_sub (1:ℝ)
    convert! (((h₀ s hs).add (ht.mul (h₁ s hs))).add
      (((ht.pow 2).mul (h₂ s hs)).div_const 2) |>.add
        (((ht.pow 3).const_mul M).div_const 6)).neg using 1
    simp only [Pi.pow_apply,Nat.cast_ofNat]
    ring
  have hmono : MonotoneOn G (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hm s (interior_subset hs))))
      (by norm_num)
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  norm_num [G] at h
  linarith

theorem mixed_error (x y X Y a b c d A B C D : ℝ)
    (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) :
    x^3*a + 3*x^2*y*b + 3*x*y^2*c + y^3*d ≤
      X^3*A + 3*X^2*Y*B + 3*X*Y^2*C + Y^3*D := by
  have : 0 ≤ X := (abs_nonneg _).trans hx
  have : 0 ≤ Y := (abs_nonneg _).trans hy
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_ <;> apply (le_abs_self _).trans <;>
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)] <;> gcongr

/-- A quadratic restricted to a subinterval is controlled by its three Bernstein ordinates. -/
theorem univariate {l r s c a d M : ℝ} (hl : l ≤ s) (hr : s ≤ r)
    (h₀ : c+a*l+d*l^2 ≤ M)
    (h₁ : c+a*((l+r)/2)+d*l*r ≤ M)
    (h₂ : c+a*r+d*r^2 ≤ M) : c+a*s+d*s^2 ≤ M := by
  rcases (hl.trans hr).eq_or_lt with he|he
  · rw [le_antisymm hr (he ▸ hl)]
    exact h₂
  apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.mpr he) 2)
  have : 0 ≤ s-l := sub_nonneg.mpr hl
  have : 0 ≤ r-s := sub_nonneg.mpr hr
  linear_combination (r-s)^2 * h₀ + 2*(s-l)*(r-s)*h₁ + (s-l)^2*h₂

def control (c a b d e f i ii j jj : ℝ) : ℝ := c+a*i+b*j+d*ii+e*i*j+f*jj

def ordinates (l r : ℝ) : Set (ℝ × ℝ) := {(l,l^2), ((l+r)/2,l*r), (r,r^2)}

theorem bernstein {c a b d e f l r m n x y M : ℝ}
    (hx : x ∈ Icc l r) (hy : y ∈ Icc m n)
    (hc : ∀ i ∈ ordinates l r, ∀ j ∈ ordinates m n,
      control c a b d e f i.1 i.2 j.1 j.2 ≤ M) :
    control c a b d e f x (x^2) y (y^2) ≤ M := by
  have h (i : ℝ × ℝ) (hi : i ∈ ordinates l r) :
      i.1*a+c+d*i.2+(b+e*i.1)*y+f*y^2 ≤ M := by
    apply univariate hy.1 hy.2
    · have z := hc i hi (m,m^2) (by simp [ordinates])
      unfold control at z
      linarith only [z]
    · have z := hc i hi ((m+n)/2,m*n) (by simp [ordinates])
      unfold control at z
      linarith only [z]
    · have z := hc i hi (n,n^2) (by simp [ordinates])
      unfold control at z
      linarith only [z]
  unfold control
  have h₁ := h (l,l^2) (by simp [ordinates])
  have h₂ := h ((l+r)/2,l*r) (by simp [ordinates])
  have h₃ := h (r,r^2) (by simp [ordinates])
  have hv : c+b*y+f*y^2+(a+e*y)*x+d*x^2 ≤ M := by
    apply univariate hx.1 hx.2 <;> linarith only [h₁,h₂,h₃]
  linarith only [hv]

/-- Treating the base term exactly leaves just one cubic, -α·δt²·δu. -/
theorem base_error (α t u x y X Y : ℝ) (hα : 0 ≤ α) (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    (t+x)*(1-α*(1+(t+x))*(u+y)) ≤
      t*(1-α*(1+t)*u) + x*(1-α*(1+2*t)*u) - α*t*(1+t)*y -
      α*x^2*u - α*x*(1+2*t)*y + α*X^2*Y := by
  have hp : 0 ≤ X := le_trans (abs_nonneg _) hx
  have h : -(α*x^2*y) ≤ α*X^2*Y := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg hα]
    gcongr
  linarith only [h]

/-- The two mixed terms in the cubic directional derivative have coefficient three. -/
theorem directional_upper (f₀ f₁ f₂ : ℝ → ℝ) (d₃₀ d₂₁ d₁₂ d₀₃ : ℝ → ℝ)
    (x y X Y A B C D : ℝ) (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (h₀ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f₀ (f₁ s) s)
    (h₁ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (h₂ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f₂
      (x^3*d₃₀ s + 3*x^2*y*d₂₁ s + 3*x*y^2*d₁₂ s + y^3*d₀₃ s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, |d₃₀ s| ≤ A ∧ |d₂₁ s| ≤ B ∧ |d₁₂ s| ≤ C ∧ |d₀₃ s| ≤ D) :
    f₀ 1 ≤ f₀ 0 + f₁ 0 + f₂ 0/2 +
      (X^3*A/6 + X^2*Y*B/2 + X*Y^2*C/2 + Y^3*D/6) := by
  have he := quadratic_error f₀ f₁ f₂
    (fun s => x^3*d₃₀ s + 3*x^2*y*d₂₁ s + 3*x*y^2*d₁₂ s + y^3*d₀₃ s)
    (X^3*A + 3*X^2*Y*B + 3*X*Y^2*C + Y^3*D) h₀ h₁ h₂ (by
      intro s hs
      obtain ⟨h,k,l,m⟩ := hb s hs
      exact mixed_error _ _ _ _ _ _ _ _ _ _ _ _ hx hy h k l m)
  linarith only [he]

/- On every subrectangle both arguments of the profile have a closed range.
No restriction on changes of slope is used. -/
structure Knot where
  x : ℝ
  h : ℝ

def chain (k : Knot) : List Knot → Prop
  | [] => k.h = 0
  | b :: xs => 0 ≤ k.h ∧ k.x < b.x ∧ chain b xs

def interp (k b : Knot) (u : ℝ) :=
  (k.h*(b.x-u) + b.h*(u-k.x))/(b.x-k.x)

def profile (k : Knot) : List Knot → ℝ → ℝ
  | [], _ => 0
  | b :: xs, u => if u ≤ b.x then interp k b u else profile b xs u

def moment (k : Knot) : List Knot → ℝ
  | [] => 0
  | b :: xs =>
      (b.x-k.x)*((2*k.x+b.x)*k.h+(k.x+2*b.x)*b.h)/6 + moment b xs

variable {k r : Knot} {ks : List Knot} {L R D u : ℝ}

theorem chain.height (h : chain k ks) : 0 ≤ k.h := by
  cases ks with
  | nil => exact le_of_eq (Eq.symm (show k.h = 0 from h))
  | cons r xs => exact h.1

theorem at_left (h : chain k ks) : profile k ks k.x = k.h := by
  cases ks with
  | nil => exact Eq.symm h
  | cons r xs =>
    have hh : k.x < r.x := h.2.1
    rw [profile,ite_eq_left hh.le,interp,sub_self,mul_zero,add_zero]
    exact mul_div_cancel_right₀ _ (sub_pos.mpr hh).ne'

theorem next_profile {xs : List Knot} (h : chain k (r::xs)) (hu : r.x ≤ u) :
    profile k (r::xs) u = profile r xs u := by
  rcases hu.eq_or_lt with he|he
  · subst u
    rw [profile,ite_eq_left le_rfl,at_left h.2.2,interp,sub_self,mul_zero,zero_add]
    exact mul_div_cancel_right₀ _ (sub_pos.mpr h.2.1).ne'
  · rw [profile,ite_eq_right he.not_ge]

theorem profile_nonneg (h : chain k ks) (hu : k.x ≤ u) : 0 ≤ profile k ks u := by
  induction ks generalizing k with
  | nil => exact le_rfl
  | cons r xs ih =>
    rw [profile]
    split
    · rename_i hv
      exact div_nonneg (add_nonneg (mul_nonneg h.1 (sub_nonneg.mpr hv))
        (mul_nonneg (chain.height h.2.2) (sub_nonneg.mpr hu))) (sub_pos.mpr h.2.1).le
    · rename_i hv
      exact ih h.2.2 (le_of_not_ge hv)

theorem interp_floor (hr : k.x < r.x) (hu : u ∈ Icc L R)
    (hl : D ≤ interp k r L) (hh : D ≤ interp k r R) : D ≤ interp k r u := by
  have h := sub_pos.mpr hr
  rw [interp,le_div_iff₀ h] at hl hh ⊢
  rcases le_total k.h r.h with e|e
  · nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hu.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hu.2)]

theorem profile_floor (h : chain k ks) (hu : u ∈ Icc L R)
    (hl : D ≤ profile k ks L) (hr : D ≤ profile k ks R)
    (hk : ∀ b ∈ ks, b.x ∈ Icc L R → D ≤ b.h) :
    D ≤ profile k ks u := by
  induction ks generalizing k L with
  | nil => exact hl
  | cons b xs ih =>
    by_cases hR : R ≤ b.x
    · rw [profile,ite_eq_left hR] at hr
      rw [profile,ite_eq_left (hu.1.trans (hu.2.trans hR))] at hl
      rw [profile,ite_eq_left (hu.2.trans hR)]
      exact interp_floor h.2.1 hu hl hr
    have hR' := le_of_not_ge hR
    rw [next_profile h hR'] at hr
    by_cases hL : b.x ≤ L
    · rw [next_profile h hL] at hl
      rw [next_profile h (hL.trans hu.1)]
      exact ih h.2.2 hu hl hr (fun v hv => hk v (List.mem_cons_of_mem _ hv))
    have hL' := le_of_not_ge hL
    have hb := hk b List.mem_cons_self ⟨hL',hR'⟩
    rw [← at_left h.2.2] at hb
    rcases le_total u b.x with hv|hv
    · rw [← next_profile h le_rfl,profile,ite_eq_left le_rfl] at hb
      rw [profile,ite_eq_left hL'] at hl
      rw [profile,ite_eq_left hv]
      exact interp_floor h.2.1 ⟨hu.1,hv⟩ hl hb
    · rw [next_profile h hv]
      exact ih h.2.2 ⟨hv,hu.2⟩ hb hr (fun v hvm hvx =>
        hk v (List.mem_cons_of_mem _ hvm) ⟨hL'.trans hvx.1,hvx.2⟩)

theorem two_floors (h : chain k ks) {t a b c d K : ℝ} (ht : 0 ≤ t)
    (ht' : t ∈ Icc a b) (ha : 0 ≤ a) (hu : u ∈ Icc c d) (hc : 0 ≤ c)
    (hl : D ≤ profile k ks c) (hr : D ≤ profile k ks d)
    (hk : ∀ q ∈ ks, q.x ∈ Icc c d → D ≤ q.h)
    (hL : K ≤ profile k ks (a*c)) (hR : K ≤ profile k ks (b*d))
    (hK : ∀ q ∈ ks, q.x ∈ Icc (a*c) (b*d) → K ≤ q.h) (hn : 0 ≤ K) :
    D + a^6*K ≤ profile k ks u + t^6*profile k ks (t*u) := by
  have hx : t*u ∈ Icc (a*c) (b*d) :=
    ⟨mul_le_mul ht'.1 hu.1 hc ht, mul_le_mul ht'.2 hu.2 (hc.trans hu.1) (ht.trans ht'.2)⟩
  exact add_le_add (profile_floor h hu hl hr hk) (mul_le_mul
    (pow_le_pow_left₀ ha ht'.1 6) (profile_floor h hx hL hR hK) hn (pow_nonneg ht _))

theorem seg_moment (hr : k.x < r.x) :
    IntegrableOn (fun x => x*interp k r x) (Ioc k.x r.x) ∧
    ∫ x in Ioc k.x r.x, x*interp k r x =
      (r.x-k.x)*((2*k.x+r.x)*k.h+(k.x+2*r.x)*r.h)/6 := by
  have hd := (sub_pos.mpr hr).ne'
  have hi := (show Continuous (fun x => x*interp k r x) by
    unfold interp
    fun_prop).intervalIntegrable (μ := volume) k.x r.x
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hi, ?_⟩
  let F := fun x : ℝ =>
    ((k.h*r.x-r.h*k.x)*x^2/2+(r.h-k.h)*x^3/3)/(r.x-k.x)
  have hdiff (s : ℝ) : HasDerivAt F (s*interp k r s) s := by
    convert! ((((hasDerivAt_id' s).pow 2).const_mul (k.h*r.x-r.h*k.x)).div_const 2 |>.add
      ((((hasDerivAt_id' s).pow 3).const_mul (r.h-k.h)).div_const 3)).div_const (r.x-k.x) using 1
    unfold interp
    norm_num
    ring
  rw [← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x) hi]
  dsimp [F]
  field_simp
  ring

theorem profile_moment (h : chain k ks) :
    IntegrableOn (fun x => x*profile k ks x) (Ioi k.x) ∧
    ∫ x in Ioi k.x, x*profile k ks x = moment k ks := by
  induction ks generalizing k with
  | nil => simp [profile,moment]
  | cons r xs ih =>
    obtain ⟨hr,er⟩ := ih h.2.2
    obtain ⟨hl,el⟩ := seg_moment h.2.1
    have eq₁ : EqOn (fun x => x*profile k (r::xs) x) (fun x => x*interp k r x) (Ioc k.x r.x) :=
      fun x hx => by simp only [profile, ite_eq_left hx.2]
    have eq₂ : EqOn (fun x => x*profile k (r::xs) x) (fun x => x*profile r xs x) (Ioi r.x) :=
      fun x hx => by simp only [profile, ite_eq_right (not_le.mpr (show r.x < x from hx))]
    have hl' := hl.congr_fun eq₁.symm measurableSet_Ioc
    have hr' := hr.congr_fun eq₂.symm measurableSet_Ioi
    have hs : Disjoint (Ioc k.x r.x) (Ioi r.x) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂
    rw [← Ioc_union_Ioi_eq_Ioi h.2.1.le]
    refine ⟨hl'.union hr', ?_⟩
    rw [setIntegral_union hs measurableSet_Ioi hl' hr',
      setIntegral_congr_fun measurableSet_Ioc eq₁,setIntegral_congr_fun measurableSet_Ioi eq₂,
      el,er,moment]

theorem majorant_moment (h : chain k ks) (hz : k.x = 0) :
    IntegrableOn (fun x : ℝ => x^2*(profile k ks x/x)) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), x^2*(profile k ks x/x) = moment k ks := by
  have he : (fun x : ℝ => x^2*(profile k ks x/x)) = fun x => x*profile k ks x := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  rw [he]
  simpa only [hz] using profile_moment h

/-- Upper envelope for every monomial, including intervals starting before the maximum. -/
theorem joint_envelope {z z₀ : ℝ} (j : ℕ) (hz : 0 ≤ z) (hl : z₀ ≤ z) :
    z^j * Real.exp (-z) ≤ max (j:ℝ) z₀ ^ j * Real.exp (-max (j:ℝ) z₀) := by
  by_cases h : j = 0
  · subst j
    simp only [Nat.cast_zero,pow_zero,one_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact max_le hz hl
  have hj : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rcases le_total (j:ℝ) z₀ with hv|hv
  · rw [max_eq_right hv]
    exact joint_antitone (hj.trans_le hv) hv hl
  rw [max_eq_left hv]
  have h₁ : z/j ≤ Real.exp ((z-j)/j) := by
    rw [show z/j = (z-j)/j+1 by field_simp; ring]
    exact Real.add_one_le_exp _
  have h₂ := pow_le_pow_left₀ (div_nonneg hz hj.le) h₁ j
  rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hj.ne'] at h₂
  have h₃ := (div_le_iff₀ (pow_pos hj j)).mp h₂
  refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_
  rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  ring_nf
  exact le_rfl

theorem gap_decay {q p U u : ℝ} (j : ℕ) (hp : 0 ≤ p) (hq : p < q)
    (hu : 0 < U) (hv : U ≤ u) (hj : (j:ℝ) ≤ (q-p)*U^2) :
    (q*u^2)^j * Real.exp (-((q-p)*u^2)) ≤
      (q*U^2)^j * Real.exp (-((q-p)*U^2)) := by
  have hq' := sub_pos.mpr hq
  have h := joint_antitone (mul_pos hq' (pow_pos hu 2)) hj
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hv 2) hq'.le)
  have he (t : ℝ) : q*t^2 = q/(q-p)*((q-p)*t^2) := by field_simp
  rw [he u,he U,mul_pow,mul_pow (q/(q-p)) _ j, mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (div_nonneg (hp.trans hq.le) hq'.le) _)

def quadratic (a b c x : ℝ) := a + b*x + c*x^2

theorem decreasing_quad {c p U : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ U) (hu : U ≤ u)
    (hc : c ≤ 0) (hb : b+2*(p*U^2)*c ≤ 0) :
    quadratic a b c (p*u^2) ≤ quadratic a b c (p*U^2) := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) hp
  unfold quadratic
  linear_combination (p*u^2-p*U^2)*hb + (p*u^2-p*U^2)^2*hc

/-- After dividing by exp(-p*u²), the leading quadratic is decreasing and
all faster columns are bounded by their absolute coefficients at U. -/
theorem direct_sign {ι : Type} [Fintype ι] {p U c : ℝ} (q v : ι → ℝ) (j : ι → ℕ)
    (hp : 0 ≤ p) (hl : 0 < U) (hu : U ≤ u) (hc : c ≤ 0)
    (hb : b+2*(p*U^2)*c ≤ 0) (hq : ∀ i, p < q i)
    (hj : ∀ i, (j i:ℝ) ≤ (q i-p)*U^2)
    (h₀ : quadratic a b c (p*U^2) +
      ∑ i, |v i| *((q i*U^2)^j i * Real.exp (-((q i-p)*U^2))) ≤ 0) :
    quadratic a b c (p*u^2)*Real.exp (-(p*u^2)) +
      ∑ i, v i*((q i*u^2)^j i * Real.exp (-(q i*u^2))) ≤ 0 := by
  have hsum : ∑ i, v i*((q i*u^2)^j i*Real.exp (-((q i-p)*u^2))) ≤
      ∑ i, |v i| *((q i*U^2)^j i*Real.exp (-((q i-p)*U^2))) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul (le_abs_self _)
      (gap_decay _ hp (hq i) hl hu (hj i)) ?_ (abs_nonneg _)
    have := hp.trans (hq i).le
    positivity
  have hd := (add_le_add (decreasing_quad (a := a) hp hl.le hu hc hb) hsum).trans h₀
  have hh := mul_nonpos_of_nonpos_of_nonneg hd (Real.exp_pos (-(p*u^2))).le
  rw [add_mul, Finset.sum_mul] at hh
  refine le_trans (le_of_eq (congrArg (_ + ·) (Finset.sum_congr rfl ?_))) hh
  intro i _
  rw [mul_assoc,mul_assoc,← Real.exp_add]
  ring_nf

theorem rate_upper (r : Rate) (hb : 0 < r.A) :
    r.rate a ≤ (r.C/r.A)*a^2 := by
  rw [Rate.rate,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg r.hc.le (sq_nonneg _)) hb
    (le_add_of_nonneg_right (mul_nonneg r.hb (sq_nonneg _)))

theorem scaled_pref {q t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hq : 0 ≤ q) (h : s ≤ q*t^2) :
    (s/Real.pi)^(3/2:ℝ)/t ≤ (q/Real.pi)^(3/2:ℝ)*t^2 := by
  have hm := Real.rpow_le_rpow (div_nonneg hs Real.pi_pos.le)
    (div_le_div_of_nonneg_right h Real.pi_pos.le) (by norm_num : (0:ℝ) ≤ 3/2)
  have he : (t^2:ℝ)^(3/2:ℝ) = t^3 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    norm_num
  rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hq Real.pi_pos.le) (sq_nonneg _),he] at hm
  rw [div_le_iff₀ ht]
  exact hm.trans_eq (by ring)

theorem pure_radial (s : MellinCertSpec) (hy : s.nBY = 0) (α δ U cap : ℝ)
    (h : ℝ → ℝ) (hn : ∀ u ≥ 0, 0 ≤ h u) (hc : 0 ≤ cap)
    (small : ∀ t ∈ Ioc (0:ℝ) 1, t ≤ δ → ∀ u ∈ Ioc 0 U,
      t*(1-α*(1+t)*u) + 2*u*hermiteSum s t u ≤ cap)
    (floor : ∀ u ∈ Ioc (0:ℝ) U, δ^2*cap ≤ h u)
    (large : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u > 0, U ≤ u →
      1/u + 2*(hermiteSum s t u/t) ≤ α*(1+t))
    (compact : ∀ t ∈ Ioc (0:ℝ) 1, δ ≤ t → ∀ u ∈ Ioc 0 U,
      radialV α t u (hermiteSum s t u) 0 ≤ h u+t^6*h (t*u)) :
    MellinReducedOK s α (fun u => h u/u) := by
  apply (reduced_iff_radial s α h).mpr
  intro t ht u hu
  have hzero : yukawaSum s t u = 0 := by
    have : IsEmpty (Fin s.nBY) := hy.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    simp [yukawaSum]
  rw [hzero]
  have hH := hn _ (mul_nonneg ht.1.le hu.le)
  rcases le_total U u with hv|hv
  · exact large_tail ht.1 hu (by simpa using large t ht u hu hv) (hn _ hu.le) hH
  rcases le_total t δ with hd|hd
  · apply small_tail ht.1 hd hc _ (floor u ⟨hu,hv⟩) hH
    simpa only [add_zero, mul_assoc] using small t ht hd u ⟨hu,hv⟩
  exact compact t ht hd u ⟨hu,hv⟩

theorem majorant_nonneg (h : chain k ks) (hz : k.x = 0) :
    ∀ x ≥ 0, 0 ≤ profile k ks x/x :=
  fun _ hx => div_nonneg (profile_nonneg h (hz.symm ▸ hx)) hx

theorem exact_cost (s : MellinCertSpec) (α C : ℝ) (h : chain k ks) (hz : k.x = 0)
    (bound : α + c0 s + 4*(31415926535897932385/10000000000000000000)*moment k ks ≤ C) :
    α + c0 s + 4*Real.pi*(∫ u in Ioi (0:ℝ), u^2*(profile k ks u/u)) ≤ C := by
  have hi := majorant_moment h hz
  have hn : 0 ≤ moment k ks := by
    rw [← hi.2]
    exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (sq_nonneg _) (majorant_nonneg h hz _ hu.le)
  rw [hi.2]
  have hp : Real.pi ≤ (31415926535897932385/10000000000000000000:ℝ) := by
    linarith [Real.pi_lt_d20]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4)) hn)) bound


theorem rate_mono (r : Rate) (ha : 0 < a) (hab : a ≤ b) : r.rate a ≤ r.rate b := by
  rw [Rate.rate,Rate.rate,div_le_div_iff₀ (r.den_pos ha) (r.den_pos (ha.trans_le hab))]
  unfold Rate.den
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2) (mul_nonneg r.hc.le r.ha)
  linarith only [h]

theorem w_mono (r : Rate) (ha : 0 < a) (hab : a ≤ b) : r.w a ≤ r.w b := by
  rw [Rate.w,Rate.w,div_le_div_iff₀ (r.den_pos ha) (r.den_pos (ha.trans_le hab))]
  unfold Rate.den
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2) (mul_nonneg r.hb r.ha)
  linarith only [h]

theorem panel_upper (h : chain k ks) {t a b c d z K : ℝ}
    (ht : 0 ≤ t) (ht' : t ∈ Icc a b) (ha : 0 ≤ a)
    (hu : u ∈ Icc c d) (hc : 0 ≤ c)
    (hl : D ≤ profile k ks c) (hr : D ≤ profile k ks d)
    (hk : ∀ q ∈ ks, q.x ∈ Icc c d → D ≤ q.h)
    (hL : K ≤ profile k ks (a*c)) (hR : K ≤ profile k ks (b*d))
    (hK : ∀ q ∈ ks, q.x ∈ Icc (a*c) (b*d) → K ≤ q.h) (hn : 0 ≤ K)
    {C A B F E G l r m n x y M : ℝ}
    (hx : x ∈ Icc l r) (hy : y ∈ Icc m n)
    (hp : z ≤ control C A B F E G x (x^2) y (y^2))
    (hctrl : ∀ i ∈ ordinates l r, ∀ j ∈ ordinates m n,
      control C A B F E G i.1 i.2 j.1 j.2 ≤ M)
    (hcontact : b^2 * max 0 M ≤ D+a^6*K) :
    t^2*z ≤ profile k ks u+t^6*profile k ks (t*u) := by
  have hz := hp.trans (bernstein hx hy hctrl)
  have hh := two_floors h ht ht' ha hu hc hl hr hk hL hR hK hn
  calc
    t^2*z ≤ t^2 * max 0 M := mul_le_mul_of_nonneg_left (hz.trans (le_max_right _ _)) (sq_nonneg _)
    _ ≤ b^2 * max 0 M := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht ht'.2 2) (le_max_left _ _)
    _ ≤ _ := hcontact.trans hh


/-- Each step is linear in the signed Gram coefficient. Equal powers may be
collected before performing interval arithmetic. -/
structure Term where
  r : Rate
  c : ℝ
  k : ℕ
  l : ℕ
  m : ℕ
  i : ℕ
  j : ℕ

def Term.eval (p : Term) (t u : ℝ) :=
  p.c*p.r.atom p.k p.l p.m p.i p.j t u

def Term.stepT (p : Term) : List Term :=
  [⟨p.r,p.c*((3:ℝ)+2*(p.m:ℝ)+2*(p.k:ℝ)-p.i),p.k,p.l+1,p.m,p.i+1,p.j⟩,
   ⟨p.r,p.c*(-2*(p.l:ℝ)-p.i),p.k+1,p.l,p.m,p.i+1,p.j⟩,
   ⟨p.r,-2*p.c,p.k,p.l+1,p.m+1,p.i+1,p.j⟩]

def Term.stepU (p : Term) : List Term :=
  [⟨p.r,p.c*((1:ℝ)+2*(p.m:ℝ)-p.j),p.k,p.l,p.m,p.i,p.j+1⟩,
   ⟨p.r,-2*p.c,p.k,p.l,p.m+1,p.i,p.j+1⟩]

def value (P : List Term) (t u : ℝ) := (P.map fun p => p.eval t u).sum
def stepT (P : List Term) := P.flatMap Term.stepT
def stepU (P : List Term) := P.flatMap Term.stepU

theorem value_append (P S : List Term) (t u : ℝ) :
    value (P++S) t u = value P t u + value S t u := by
  simp [value]

theorem value_cons (p : Term) (P : List Term) (t u : ℝ) :
    value (p::P) t u = p.eval t u + value P t u := by
  simp [value]

theorem steps_commute (p : Term) (t u : ℝ) :
    value (stepT p.stepU) t u = value (stepU p.stepT) t u := by
  simp only [stepT,stepU,Term.stepT,Term.stepU,value,Term.eval,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_add,Nat.cast_one]
  ring

theorem commute (P : List Term) (t u : ℝ) :
    value (stepT (stepU P)) t u = value (stepU (stepT P)) t u := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change value (stepT (p.stepU ++ stepU P)) t u =
      value (stepU (p.stepT ++ stepT P)) t u
    rw [show ∀ x y, stepT (x++y) = stepT x ++ stepT y from
      fun x y => List.flatMap_append (f := Term.stepT) (xs := x) (ys := y),
      show ∀ x y, stepU (x++y) = stepU x ++ stepU y from
      fun x y => List.flatMap_append (f := Term.stepU) (xs := x) (ys := y)]
    rw [value_append,value_append,steps_commute p,ih]

def path (P : List Term) (t u x y s : ℝ) := value P (t+s*x) (u+s*y)

theorem Term.slope (p : Term) (t u x y s : ℝ) (ht : 0 < t+s*x) (hu : 0 < u+s*y) :
    HasDerivAt (fun q => p.eval (t+q*x) (u+q*y))
      (x*path p.stepT t u x y s + y*path p.stepU t u x y s) s := by
  have aux (c d : ℝ) (hh : 0 < c+s*d) :
      Rel (fun q => c+q*d) s (d/(c+s*d)) := by
    unfold Rel
    rw [mul_div_cancel₀ _ hh.ne']
    simpa using ((hasDerivAt_id' s).mul_const d).const_add c
  have h := p.r.atom_rel p.k p.l p.m p.i p.j (aux t x ht) (aux u y hu) ht hu
  unfold Rel at h
  convert! h.const_mul p.c using 1
  simp only [path,Term.stepT,Term.stepU,value,Term.eval,Rate.dt,Rate.du,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rate.atom,pow_succ,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem path_slope (P : List Term) (t u x y s : ℝ) (ht : 0 < t+s*x) (hu : 0 < u+s*y) :
    HasDerivAt (path P t u x y)
      (x*path (stepT P) t u x y s + y*path (stepU P) t u x y s) s := by
  induction P with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) (x*0+y*0) s
    simpa using hasDerivAt_const s (0:ℝ)
  | cons p P ih =>
    convert! (p.slope t u x y s ht hu).add ih using 1
    · change x*value (p.stepT ++ stepT P) _ _ + y*value (p.stepU ++ stepU P) _ _ = _
      rw [value_append,value_append]
      unfold path
      ring

theorem third_commute (P : List Term) (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    value (stepT (stepU (stepU P))) t u = value (stepU (stepU (stepT P))) t u := by
  rw [commute]
  have h : path (stepT (stepU P)) t u 0 1 = path (stepU (stepT P)) t u 0 1 := by
    funext s
    exact commute P _ _
  have d (L) := path_slope L t u 0 1 0 (by simpa using ht) (by simpa using hu)
  have h₁ := d (stepT (stepU P))
  rw [h] at h₁
  simpa [path] using h₁.unique (d (stepU (stepT P)))

/-- Total-degree two Taylor bound from the homogeneous coefficient recursion.
The segment need only stay positive. Its containing closed box may touch u=0. -/
theorem taylor_terms (P : List Term) (t u x y X Y A B C D : ℝ)
    (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (ht : ∀ s ∈ Icc (0:ℝ) 1, 0 < t+s*x) (hu : ∀ s ∈ Icc (0:ℝ) 1, 0 < u+s*y)
    (hb : ∀ s ∈ Icc (0:ℝ) 1,
      |path (stepT (stepT (stepT P))) t u x y s| ≤ A ∧
      |path (stepU (stepT (stepT P))) t u x y s| ≤ B ∧
      |path (stepU (stepU (stepT P))) t u x y s| ≤ C ∧
      |path (stepU (stepU (stepU P))) t u x y s| ≤ D) :
    value P (t+x) (u+y) ≤ value P t u +
      (x*value (stepT P) t u + y*value (stepU P) t u) +
      (x^2*value (stepT (stepT P)) t u + 2*x*y*value (stepU (stepT P)) t u +
        y^2*value (stepU (stepU P)) t u)/2 +
      (X^3*A/6 + X^2*Y*B/2 + X*Y^2*C/2 + Y^3*D/6) := by
  let F := fun L s => path L t u x y s
  let G := fun s => x*F (stepT P) s+y*F (stepU P) s
  let H := fun s =>
    x^2*F (stepT (stepT P)) s + 2*x*y*F (stepU (stepT P)) s +
      y^2*F (stepU (stepU P)) s
  have hd (L s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (F L) (x*F (stepT L) s+y*F (stepU L) s) s :=
    path_slope L _ _ _ _ _ (ht s hs) (hu s hs)
  have hg (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt G (H s) s := by
    convert! ((hd (stepT P) s hs).const_mul x).add ((hd (stepU P) s hs).const_mul y) using 1
    dsimp only [F,H,path]
    rw [commute P]
    ring
  have hh (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt H
      (x^3*F (stepT (stepT (stepT P))) s + 3*x^2*y*F (stepU (stepT (stepT P))) s +
       3*x*y^2*F (stepU (stepU (stepT P))) s + y^3*F (stepU (stepU (stepU P))) s) s := by
    convert! (((hd (stepT (stepT P)) s hs).const_mul (x^2)).add
      ((hd (stepU (stepT P)) s hs).const_mul (2*x*y))).add
      ((hd (stepU (stepU P)) s hs).const_mul (y^2)) using 1
    dsimp only [F,path]
    rw [commute (stepT P),third_commute P _ _ (ht s hs) (hu s hs)]
    ring
  have he := directional_upper (F P) G H (F (stepT (stepT (stepT P))))
    (F (stepU (stepT (stepT P)))) (F (stepU (stepU (stepT P)))) (F (stepU (stepU (stepU P))))
    x y X Y A B C D hx hy (hd P) hg hh hb
  simpa only [F,G,H,path,one_mul,zero_mul,add_zero] using he


/- Expansion into homogeneous monomials for the base E block. -/
def lagTerms (r : Rate) (c : ℝ) (k l : ℕ) (m : ℕ) : List Term :=
  let v := fun z a => Term.mk r (c*a) k l z 0 0
  match m with
  | 0 => [v 0 1]
  | 1 => [v 0 (3/2),v 1 (-1)]
  | 2 => [v 0 (15/4),v 1 (-5),v 2 1]
  | 3 => [v 0 (105/8),v 1 (-105/4),v 2 (21/2),v 3 (-1)]
  | 4 => [v 0 (945/16),v 1 (-315/2),v 2 (189/2),v 3 (-18),v 4 1]
  | _ => []

theorem lagTerms_value (r : Rate) (c t u : ℝ) (k l m : ℕ) (hm : m ≤ 4) :
    value (lagTerms r c k l m) t u =
    c*u*r.w t^k*r.v t^l*hermiteSingle (r.rate t) m u := by
  interval_cases m <;>
    simp [lagTerms,value,Term.eval,Rate.atom,Rate.z,hermiteSingle,hermiteLaguerre] <;> ring

def directRate {p : ℝ} (hp : 0 < p) : Rate :=
  ⟨0,1,p,le_rfl,zero_le_one,by norm_num,hp⟩

def scaledRate {p : ℝ} (hp : 0 < p) : Rate :=
  ⟨1,0,p,zero_le_one,le_rfl,by norm_num,hp⟩

def pairRate {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : Rate :=
  ⟨p,q,p*q,hp.le,hq.le,add_pos hp hq,mul_pos hp hq⟩

variable {n : ℕ}

def entries (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (c : ℝ) :
    Option (Fin n × Fin 3) → Option (Fin n × Fin 3) → List Term
  | none, none => []
  | some i, none => lagTerms (directRate (hp i.1)) c 0 0 i.2
  | none, some j => lagTerms (scaledRate (hp j.1)) c 0 0 j.2
  | some i, some j => lagTerms (pairRate (hp i.1) (hp j.1)) c i.2 j.2 (i.2.val+j.2.val)

theorem entries_value (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (c t u : ℝ)
    (ht : 0 < t) (i j : Option (Fin n × Fin 3)) :
    value (entries p hp c i j) t u = c*u*hermiteEntry p 1 t u i j := by
  rcases i with _ | i <;> rcases j with _ | j
  · simp [entries,value,hermiteEntry]
  · rw [entries,lagTerms_value _ _ _ _ _ _ _ (by omega)]
    simp [hermiteEntry,scaledRate,Rate.rate,Rate.den]
  · rw [entries,lagTerms_value _ _ _ _ _ _ _ (by omega)]
    simp [hermiteEntry,directRate,Rate.rate,Rate.den,ht.ne']
  · rw [entries,lagTerms_value _ _ _ _ _ _ _ (by omega)]
    simp only [hermiteEntry,hermitePair,pairRate,Rate.rate,Rate.den,Rate.w,Rate.v,one_pow,mul_one]
    rw [mul_assoc (p i.1) (p j.1)]
    ring

def combine {ι : Type} [Fintype ι] (f : ι → List Term) :=
  Finset.univ.toList.flatMap f

theorem value_combine {ι : Type} [Fintype ι] (f : ι → List Term) (t u : ℝ) :
    value (combine f) t u = ∑ i, value (f i) t u := by
  have h (l : List ι) : value (l.flatMap f) t u = (l.map fun i => value (f i) t u).sum := by
    induction l with
    | nil => rfl
    | cons i vs ih => rw [List.flatMap_cons,value_append,ih,List.map_cons,List.sum_cons]
  rw [combine,h,Finset.sum_map_toList]

def blockTerms (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (B : MellinBlock (Fin n × Fin 3)) :=
  combine fun i => combine fun j =>
    entries p hp (2 * ∑ l, B.coeff l i * B.coeff l j) i j

theorem blockTerms_value (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (B : MellinBlock (Fin n × Fin 3)) (hm : B.mode = .base) (t u : ℝ) (ht : 0 < t) :
    value (blockTerms p hp B) t u =
      2*u*t*mellinBlockKernel B (hermiteEntry p) 1 t u := by
  simp only [blockTerms,value_combine,entries_value _ _ _ _ _ ht,
    mellinBlockKernel,hm,ModMode.eval,one_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin B.rank))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin B.rank))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  field_simp

def allTerms (s : MellinCertSpec) :=
  combine fun i => blockTerms s.p s.p_pos (s.E i)

theorem allTerms_value (s : MellinCertSpec) (hm : ∀ i, (s.E i).mode = .base)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    value (allTerms s) t u = 2*u*hermiteSum s t u := by
  rw [allTerms,value_combine,hermiteSum,← mul_assoc,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => blockTerms_value _ _ _ (hm i) _ _ ht

def elevate (p : Term) : ℕ → List Term
  | 0 => [p]
  | n+1 =>
    (elevate p n).flatMap fun q =>
      [{q with k := q.k+1},{q with l := q.l+1}]

theorem elevate_value (p : Term) (m : ℕ) (t u : ℝ) (ht : 0 < t) :
    value (elevate p m) t u = p.eval t u := by
  have h (L : List Term) :
      value (L.flatMap fun q => [{q with k := q.k+1},{q with l := q.l+1}]) t u =
        value L t u := by
    induction L with
    | nil => rfl
    | cons q qs ih =>
      rw [List.flatMap_cons,value_append,ih,value_cons q qs]
      congr 1
      have he := congrArg (q.eval t u * ·) (q.r.sum_one ht)
      simp only [value,Term.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Rate.atom,pow_succ] at he ⊢
      linear_combination he
  induction m with
  | zero => simp [elevate,value]
  | succ m ih => rw [elevate,h,ih]

/-- Real coefficient vector in the same order as the integer kernel. -/
structure Jet where
  c : ℝ
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def Jet.eval (v : Jet) (x y : ℝ) :=
  control v.c v.a v.b v.d v.e v.f x (x^2) y (y^2)

def Jet.width (v w : Jet) :=
  (w.c-v.c)+(w.a-v.a)+(w.b-v.b)+(w.d-v.d)+(w.e-v.e)+(w.f-v.f)

def Jet.contains (v w z : Jet) : Prop :=
  z.c ∈ Icc v.c w.c ∧ z.a ∈ Icc v.a w.a ∧ z.b ∈ Icc v.b w.b ∧
    z.d ∈ Icc v.d w.d ∧ z.e ∈ Icc v.e w.e ∧ z.f ∈ Icc v.f w.f

theorem Jet.round {v w z : Jet} (hv : v.contains w z) (x y : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    z.eval x y ≤ v.eval x y + v.width w := by
  obtain ⟨hc,ha,hb,hd,he,hf⟩ := hv
  have h {l r j t : ℝ} (hj : j ∈ Icc l r) (ht : t ≤ 1) :
      j*t ≤ l*t + (r-l) := by
    nlinarith only [hj.2,mul_nonneg (sub_nonneg.mpr hj.1) (sub_nonneg.mpr ht)]
  have hxy : x*y ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hx' := (le_abs_self _).trans hx
  have hy' := (le_abs_self _).trans hy
  have hxx : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hyy : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  unfold eval control width
  linarith only [hc.2,h ha hx',h hb hy',h hd hxx,h he hxy,h hf hyy]

def localModel (P : List Term) (α t u X Y : ℝ) : Jet where
  c := value P t u + t*(1-α*(1+t)*u)
  a := X*value (stepT P) t u + X*(1-α*(1+2*t)*u)
  b := Y*value (stepU P) t u - α*t*(1+t)*Y
  d := X^2*value (stepT (stepT P)) t u/2 - α*X^2*u
  e := X*Y*value (stepU (stepT P)) t u - α*X*(1+2*t)*Y
  f := Y^2*value (stepU (stepU P)) t u/2

def cubic (α X Y A B C D : ℝ) :=
  X^3*A/6 + X^2*Y*B/2 + X*Y^2*C/2 + Y^3*D/6 + α*X^2*Y

theorem localModel_upper (P : List Term) (α t u x y X Y A B C D : ℝ)
    (hα : 0 ≤ α) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ht : ∀ s ∈ Icc (0:ℝ) 1, 0 < t+s*(X*x)) (hu : ∀ s ∈ Icc (0:ℝ) 1, 0 < u+s*(Y*y))
    (hb : ∀ s ∈ Icc (0:ℝ) 1,
      |path (stepT (stepT (stepT P))) t u (X*x) (Y*y) s| ≤ A ∧
      |path (stepU (stepT (stepT P))) t u (X*x) (Y*y) s| ≤ B ∧
      |path (stepU (stepU (stepT P))) t u (X*x) (Y*y) s| ≤ C ∧
      |path (stepU (stepU (stepU P))) t u (X*x) (Y*y) s| ≤ D)
    {v w : Jet} (hv : v.contains w (localModel P α t u X Y)) :
    (t+X*x)*(1-α*(1+(t+X*x))*(u+Y*y)) + value P (t+X*x) (u+Y*y) ≤
      v.eval x y + v.width w + cubic α X Y A B C D := by
  have hX' : |X*x| ≤ X := by
    rw [abs_mul, abs_of_nonneg hX]
    simpa using mul_le_mul_of_nonneg_left hx hX
  have hY' : |Y*y| ≤ Y := by
    rw [abs_mul, abs_of_nonneg hY]
    simpa using mul_le_mul_of_nonneg_left hy hY
  have he := add_le_add (base_error α t u (X*x) (Y*y) X Y hα hX' hY')
    (taylor_terms P t u _ _ X Y A B C D hX' hY' ht hu hb)
  refine he.trans (le_trans (le_of_eq ?_) (add_le_add (Jet.round hv x y hx hy)
    (le_refl (cubic α X Y A B C D))))
  dsimp only [Jet.eval,control,localModel,cubic]
  ring

theorem base_radial (s : MellinCertSpec) (hm : ∀ i, (s.E i).mode = .base)
    {t : ℝ} (ht : 0 < t) (u α : ℝ) :
    radialV α t u (hermiteSum s t u) 0 =
      t^2*(t*(1-α*(1+t)*u) + value (allTerms s) t u) := by
  rw [allTerms_value s hm ht u,radialV]
  ring


def widths : Fin 4 → ℝ := ![(445645/524288), (5592667/1048576), (17546443/524288), (210/1)]

def coefficients : Fin 7 → Fin 4 → Fin 3 → ℝ := ![![![(842274698815/274877906944), (800182983799/549755813888), (530868430557/549755813888)], ![(-3008460819723/549755813888), (1345812491885/549755813888), (-140991508771/68719476736)], ![(531652466247/274877906944), (-24719862831/8589934592), (316564777065/549755813888)], ![(324469721429/549755813888), (-424075386221/549755813888), (33207678953/274877906944)]], ![![(-203845480603/549755813888), (-239312910489/549755813888), (52518978637/549755813888)], ![(-404101717621/549755813888), (-319887263427/274877906944), (-91200753181/274877906944)], ![(884306898117/549755813888), (-654862556391/549755813888), (78293126201/274877906944)], ![(-283940832335/549755813888), (139166713339/549755813888), (19547681483/274877906944)]], ![![(192129328349/549755813888), (-19521987475/274877906944), (111256134527/274877906944)], ![(117988715287/274877906944), (118142782677/274877906944), (231618310699/549755813888)], ![(-262481561609/549755813888), (435695375145/549755813888), (32612713561/274877906944)], ![(-351494125/1073741824), (-1917771577/4294967296), (82427384259/549755813888)]], ![![(25848937175/137438953472), (11339465471/34359738368), (-99310792823/549755813888)], ![(-70034962617/549755813888), (96514285735/274877906944), (18061712091/274877906944)], ![(-43006390359/549755813888), (137422555395/549755813888), (33844400991/137438953472)], ![(52778921007/549755813888), (70455183183/549755813888), (62939057445/549755813888)]], ![![(41958934205/274877906944), (97746738721/549755813888), (3916998005/34359738368)], ![(-18057296921/34359738368), (-455961090529/549755813888), (170241432151/549755813888)], ![(78332045375/137438953472), (16291298895/34359738368), (-70707290993/549755813888)], ![(18396608271/549755813888), (-4427760025/274877906944), (189736527/34359738368)]], ![![(15836875519/274877906944), (1686506217/274877906944), (220377022275/549755813888)], ![(56540736927/137438953472), (7783754351/17179869184), (-1016820403/137438953472)], ![(29139034583/549755813888), (19951311517/549755813888), (10559764517/274877906944)], ![(-48608637/137438953472), (-1366554027/549755813888), (-3627884441/549755813888)]], ![![(-22670710375/549755813888), (-13913540145/549755813888), (2351661967/274877906944)], ![(17442738275/274877906944), (-1514106683/68719476736), (2272410365/549755813888)], ![(-129594467/549755813888), (-2836078235/274877906944), (-2391454149/274877906944)], ![(419360099/549755813888), (-53023579/549755813888), (26172211/17179869184)]]]

def contact : Fin 7 → ℝ := ![(-24946913541/549755813888), (23227568519/549755813888), (24200808775/274877906944), (-59714107921/549755813888), (-29989183461/137438953472), (-297086874473/549755813888), (-6765823433/274877906944)]

def block : MellinBlock (Fin 4 × Fin 3) where
  mode := .base
  rank := 7
  v0 := contact
  v := fun i j => coefficients i j.1 j.2

def witness : MellinCertSpec where
  nE := 4
  nY := 0
  p := widths
  a := Fin.elim0
  p_pos := by intro i; fin_cases i <;> norm_num [widths]
  a_pos := by intro i; exact Fin.elim0 i
  nBE := 1
  nBY := 0
  E := fun _ => block
  Y := Fin.elim0

def firstKnot : Knot := ⟨(0/1), (366771294186238528588372034400200908857219017371/730750818665451459101842416358141509827966271488)⟩
def knots : List Knot := [⟨(7309979/268435456), (122306596114162549404763342788507586614215573999/730750818665451459101842416358141509827966271488)⟩, ⟨(732499/16777216), (81475551637438302449594331893234821186970726413/1461501637330902918203684832716283019655932542976)⟩, ⟨(9395241/134217728), (315045624682841255823212046045604681124162271/91343852333181432387730302044767688728495783936)⟩, ⟨(32528061/268435456), (466800037729888199146165314246332887767945647/365375409332725729550921208179070754913983135744)⟩, ⟨(41686447/268435456), (11459345328099292748503716780842034984757926857/1461501637330902918203684832716283019655932542976)⟩, ⟨(5783205/33554432), (3676322526745949061796264135514104454728302899/730750818665451459101842416358141509827966271488)⟩, ⟨(50844833/268435456), (701646259924341484229297607423966702814485409/730750818665451459101842416358141509827966271488)⟩, ⟨(55424027/268435456), (57307827628782037543711038269842727422643173/730750818665451459101842416358141509827966271488)⟩, ⟨(73740799/268435456), (7065784299953732263085365509433263194204053281/1461501637330902918203684832716283019655932542976)⟩, ⟨(43739189/134217728), (2892740859653749048809308856128629351135128233/1461501637330902918203684832716283019655932542976)⟩, ⟨(24159191/67108864), (309568448370198278599572056806960674659900331/365375409332725729550921208179070754913983135744)⟩, ⟨(120176489/268435456), (1510797977059217001761232501788988334994117817/1461501637330902918203684832716283019655932542976)⟩, ⟨(143716213/268435456), (77006295554450260473770549018243331282171747/730750818665451459101842416358141509827966271488)⟩, ⟨(38871519/67108864), (45178996196369682809808828717425801764747071/1461501637330902918203684832716283019655932542976)⟩, ⟨(202565525/268435456), (334937755737787790823973582071913650215194539/1461501637330902918203684832716283019655932542976)⟩, ⟨(124822487/134217728), (39448386229029979628436345574494864199331639/1461501637330902918203684832716283019655932542976)⟩, ⟨(296724423/268435456), (24965142968451011505818252106412509893491/1427247692705959881058285969449495136382746624)⟩, ⟨(10743871/8388608), (134647624396980919201142890665496822182439401/1461501637330902918203684832716283019655932542976)⟩, ⟨(195441661/134217728), (39009239955059655239339337217637790819807709/365375409332725729550921208179070754913983135744)⟩, ⟨(3/2), (109011629815146220378912375683840983112998995/1461501637330902918203684832716283019655932542976)⟩, ⟨(15378983/8388608), (492764660589686956469263525795471761337/89202980794122492566142873090593446023921664)⟩, ⟨(601483963/268435456), (48895476538758256793714597813430157468143/365375409332725729550921208179070754913983135744)⟩, ⟨(8/1), (559/140737488355328)⟩, ⟨(65/1), (0/1)⟩]
def alpha : ℝ := (802015017621/1099511627776)
def budget : ℝ := (347498781029746235742072413590607651738135484149008782675614235403682582706690077173/315936875005671560093754083051011296956685286201647333762932932608000000000000000000)

theorem ordered : chain firstKnot knots := by
  norm_num [firstKnot,knots,chain]

theorem contact_cost : c0 witness = (27475923536586678405701/75557863725914323419136) := by
  have hzero : (∑ b, ∑ l, ((witness.Y b).v0 l)^2) = 0 := by
    have : IsEmpty (Fin witness.nBY) := inferInstanceAs (IsEmpty (Fin 0))
    simp
  rw [c0,hzero,add_zero]
  change (∑ _ : Fin 1, ∑ l : Fin 7, (contact l)^2) = _
  norm_num [contact,Fin.sum_univ_succ]

theorem budget_ok :
    alpha + c0 witness + 4*Real.pi*(∫ x in Ioi (0:ℝ), x^2*(profile firstKnot knots x/x)) ≤
      budget := by
  apply exact_cost witness alpha budget ordered (by norm_num [firstKnot])
  rw [contact_cost]
  norm_num [budget,alpha,moment,firstKnot,knots]

theorem margin : budget < (10999/10000) := by
  norm_num [budget]


/-- The unscaled contact column is the only part of the kernel that is not
bounded by a multiple of t³ as t tends to zero. -/
def directCoeff (i : Fin 4) (j : Fin 3) : ℝ := ∑ l, contact l * coefficients l i j

def directColumn (i : Fin 4) (u : ℝ) :=
  ∑ j : Fin 3, directCoeff i j * hermiteSingle (widths i) j.val u

def leadA (i : Fin 4) := directCoeff i 0 + 3/2*directCoeff i 1 + 15/4*directCoeff i 2
def leadB (i : Fin 4) := -directCoeff i 1 - 5*directCoeff i 2
def leadC (i : Fin 4) := directCoeff i 2

theorem column_eq (i : Fin 4) (u : ℝ) :
    directColumn i u = (widths i/Real.pi)^(3/2:ℝ) *
      quadratic (leadA i) (leadB i) (leadC i) (widths i*u^2) * Real.exp (-(widths i*u^2)) := by
  norm_num [directColumn,hermiteSingle,hermiteLaguerre,leadA,leadB,leadC,quadratic,
    Fin.sum_univ_succ]
  ring

theorem column_numbers :
    (leadA 0 ≤ 0 ∧ leadB 0 ≤ 2 ∧ leadC 0 ≤ -(1/5:ℝ)) ∧
    ∀ i : Fin 4, i ≠ 0 → leadA i ≤ 1 ∧ leadB i ≤ 1 ∧ leadC i ≤ 1 ∧
      2*widths 0 ≤ widths i ∧ widths i ≤ 210 := by
  constructor
  · norm_num [leadA,leadB,leadC,directCoeff,Fin.sum_univ_succ,contact,coefficients]
  · intro i hi
    fin_cases i <;>
      norm_num [widths,leadA,leadB,leadC,directCoeff,Fin.sum_univ_succ,contact,coefficients] at *

theorem column_pref {q : ℝ} (h : 4/5 ≤ q) (hu : q ≤ 210) :
    1/32 ≤ (q/Real.pi)^(3/2:ℝ) ∧ (q/Real.pi)^(3/2:ℝ) ≤ 4096 := by
  have hl : 1/8 ≤ q/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d20]
  have hh : q/Real.pi ≤ 210 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d20]
  have hp : 0 ≤ q/Real.pi := by linarith
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add_of_nonneg hp
    (by norm_num) (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]
  have h₁ : 1/4 ≤ Real.sqrt (q/Real.pi) :=
    (Real.le_sqrt (by norm_num) hp).mpr (by linarith)
  have h₂ : Real.sqrt (q/Real.pi) ≤ 16 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  constructor
  · linarith [mul_le_mul hl h₁ (by norm_num) hp]
  · linarith [mul_le_mul hh h₂ (Real.sqrt_nonneg _) (by norm_num)]

theorem column_leading {u : ℝ} (hu : 64 ≤ u) :
    directColumn 0 u ≤ -3 * Real.exp (-(widths 0*u^2)) := by
  obtain ⟨ha,hb,hc⟩ := column_numbers.1
  have hp : (4:ℝ)/5 ≤ widths 0 := by norm_num [widths]
  have hz : 100 ≤ widths 0*u^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hu 2
    linarith [mul_le_mul hp h (by norm_num) (by linarith)]
  have hq : quadratic (leadA 0) (leadB 0) (leadC 0) (widths 0*u^2) ≤ -96 := by
    let z := widths 0*u^2
    have hz' : 100 ≤ z := hz
    change leadA 0 + leadB 0*z + leadC 0*z^2 ≤ -96
    nlinarith only [ha,mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ z),
      mul_le_mul_of_nonneg_right hc (sq_nonneg z),hz',sq_nonneg (z-100)]
  rw [column_eq]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hb' := (column_pref hp (by norm_num [widths])).1
  linarith [mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ (widths 0/Real.pi)^(3/2:ℝ))]

theorem column_fast {i : Fin 4} (hi : i ≠ 0) {u : ℝ} (hu : 64 ≤ u) :
    directColumn i u ≤ Real.exp (-(widths 0*u^2)) := by
  obtain ⟨ha,hb,hc,hw,hq⟩ := column_numbers.2 i hi
  have hp : (4:ℝ)/5 ≤ widths 0 := by norm_num [widths]
  let z := widths i*u^2
  let y := (widths i-widths 0)*u^2
  have hz : 0 ≤ z := mul_nonneg (by linarith) (sq_nonneg _)
  have hy : 128 ≤ y := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hu 2
    dsimp [y]
    linarith [mul_le_mul (by linarith : 4/5 ≤ widths i-widths 0) h
      (by norm_num) (by linarith)]
  have hzy : z ≤ 2*y := by
    dsimp [z,y]
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg u)]
  have hh : quadratic (leadA i) (leadB i) (leadC i) z ≤ 1+2*y+4*y^2 := by
    unfold quadratic
    nlinarith [mul_le_mul_of_nonneg_right hb hz,mul_le_mul_of_nonneg_right hc (sq_nonneg z),
      pow_le_pow_left₀ hz hzy 2]
  have hsmall : quadratic (leadA i) (leadB i) (leadC i) z * Real.exp (-y) ≤ 1/4096 := by
    have h₀ := joint_tail hy 0 (by decide)
    have h₁ := joint_tail hy 1 (by decide)
    have h₂ := joint_tail hy 2 (by decide)
    norm_num [MellinInterval.R,Q] at h₀ h₁ h₂
    linarith [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-y)).le]
  have hpp := column_pref (by linarith : 4/5 ≤ widths i) hq
  have hn : 0 ≤ (widths i/Real.pi)^(3/2:ℝ) := by linarith [hpp.1]
  have hfinal : (widths i/Real.pi)^(3/2:ℝ) *
      (quadratic (leadA i) (leadB i) (leadC i) z * Real.exp (-y)) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hsmall hn,hpp.2]
  rw [column_eq,show -(widths i*u^2) = -y + -(widths 0*u^2) by dsimp [y]; ring,
    Real.exp_add,← mul_assoc,mul_assoc _ (quadratic _ _ _ _) (Real.exp (-y))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hfinal
    (Real.exp_pos (-(widths 0*u^2))).le

theorem direct_tail {u : ℝ} (hu : 64 ≤ u) : (∑ i : Fin 4, directColumn i u) ≤ 0 := by
  rw [Fin.sum_univ_four]
  linarith [column_leading hu,column_fast (i := 1) (by decide) hu,
    column_fast (i := 2) (by decide) hu,column_fast (i := 3) (by decide) hu]


abbrev Index := Fin 4 × Fin 3
def gram (i j : Option Index) := ∑ l, block.coeff l i * block.coeff l j

def scaled (t u : ℝ) :=
  (∑ i : Index, directCoeff i.1 i.2 * hermiteSingle (widths i.1*t^2) i.2 u) +
  ∑ i : Index, ∑ j : Index, gram (some i) (some j) *
    hermitePair (widths i.1) (widths j.1*t^2) i.2 j.2 u

theorem contact_split {t u : ℝ} (ht : 0 < t) :
    hermiteSum witness t u = (∑ i, directColumn i u) + scaled t u := by
  have hraw : hermiteSum witness t u =
      ∑ i, ∑ j, gram i j * hermiteEntry widths 1 t u i j := by
    change t*(∑ _ : Fin 1, mellinBlockKernel block (hermiteEntry widths) 1 t u) = _
    rw [Fin.sum_univ_one]
    simp only [mellinBlockKernel,show block.mode = .base from rfl,ModMode.eval,
      one_mul,gram,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin block.rank))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := Finset.univ (α := Fin block.rank))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    field_simp
  have hl (i : Index) : gram (some i) none = directCoeff i.1 i.2 :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hr (i : Index) : gram none (some i) = directCoeff i.1 i.2 := rfl
  have hd : (∑ i : Index, directCoeff i.1 i.2 * hermiteSingle (widths i.1) i.2 u) =
      ∑ i, directColumn i u := by rw [Fintype.sum_prod_type]; rfl
  rw [hraw]
  simp only [Fintype.sum_option,hermiteEntry,mul_zero,zero_add,hl,hr,one_pow,mul_one,
    Finset.sum_add_distrib,hd,scaled]

theorem coeff_small (i : Fin 4) (j : Fin 3) : |directCoeff i j| ≤ 1/4 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [directCoeff,contact,coefficients,Fin.sum_univ_succ]

theorem coeff_gram (i j : Index) : |gram (some i) (some j)| ≤ 252 := by
  have h (l : Fin 7) (i : Index) : |coefficients l i.1 i.2| ≤ 6 := by
    rcases i with ⟨a,b⟩
    fin_cases l <;> fin_cases a <;> fin_cases b <;> norm_num [coefficients]
  change |∑ l, coefficients l i.1 i.2 * coefficients l j.1 j.2| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (36:ℝ)) ?_).trans (by norm_num)
  intro l _
  rw [abs_mul]
  exact (mul_le_mul (h l i) (h l j) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem lag_cap (m : ℕ) (hm : m ≤ 4) {z : ℝ} (hz : 0 ≤ z) :
    |hermiteLaguerre m z * Real.exp (-z)| ≤ if m ≤ 2 then (13:ℝ) else 1500 := by
  have aux (j : ℕ) : z^j*Real.exp (-z) ≤ (j:ℝ)^j := by
    have h := joint_envelope j hz hz
    rw [max_eq_left (Nat.cast_nonneg _)] at h
    exact h.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by simp)))
  have h₀ : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have h₁ := aux 1
  have h₂ := aux 2
  have h₃ := aux 3
  have h₄ := aux 4
  have hp (i : ℕ) := mul_nonneg (pow_nonneg hz i) (Real.exp_pos (-z)).le
  have k₂ := hp 2
  have k₃ := hp 3
  have k₄ := hp 4
  have := Real.exp_pos (-z)
  have := mul_nonneg hz this.le
  norm_num at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> interval_cases m <;> norm_num [hermiteLaguerre] <;> linarith

theorem pref_le_3 {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 210) :
    (p/Real.pi)^(3/2:ℝ) ≤ 3*p := by
  have hn := div_nonneg hp Real.pi_pos.le
  have hv : p/Real.pi ≤ p/3 :=
    div_le_div_of_nonneg_left hp (by norm_num) (by linarith [Real.pi_gt_d20])
  have hs : Real.sqrt (p/Real.pi) ≤ 9 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add_of_nonneg hn
    (by norm_num) (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]
  linarith [mul_le_mul hv hs (Real.sqrt_nonneg _) (by positivity)]

theorem width_bounds (i : Fin 4) : 0 < widths i ∧ widths i ≤ 210 := by
  fin_cases i <;> norm_num [widths]

theorem direct_global (u : ℝ) : (∑ i, directColumn i u) ≤ 7400 := by
  have hn (i : Fin 4) : directColumn i u ≤ 3*(1/4*(3*widths i*13)) := by
    have h := width_bounds i
    have hi (j : Fin 3) : directCoeff i j * hermiteSingle (widths i) j.val u ≤
        1/4*(3*widths i*13) := by
      apply (le_abs_self _).trans
      rw [abs_mul,hermiteSingle,mul_assoc,abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (div_nonneg h.1.le Real.pi_pos.le) _)]
      have hL := lag_cap j.val (by omega) (mul_nonneg h.1.le (sq_nonneg u))
      rw [ite_eq_left (show j.val ≤ 2 by omega)] at hL
      exact mul_le_mul (coeff_small i j) (mul_le_mul (pref_le_3 h.1.le h.2) hL
        (abs_nonneg _) (by have := h.1; positivity))
        (mul_nonneg (Real.rpow_nonneg (div_nonneg h.1.le Real.pi_pos.le) _) (abs_nonneg _))
        (by norm_num)
    exact (Finset.sum_le_sum (fun j _ => hi j)).trans_eq (by norm_num)
  refine (Finset.sum_le_sum (fun i _ => hn i)).trans ?_
  norm_num [Fin.sum_univ_succ,widths]

theorem single_scaled (i : Fin 4) {t p : ℝ} (ht : 0 < t)
    (hp : 0 ≤ p) (hs : p ≤ widths i*t^2) (m : ℕ) (hm : m ≤ 4) (u : ℝ) :
    |hermiteSingle p m u| ≤ 945000*t^3 := by
  obtain ⟨hw,hw'⟩ := width_bounds i
  have hv := (div_le_iff₀ ht).mp (scaled_pref ht hp hw.le hs)
  have hi := (pref_le_3 hw.le hw').trans (show 3*widths i ≤ 630 by linarith)
  have he := hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi (sq_nonneg _)) ht.le)
  have hL : |hermiteLaguerre m (p*u^2)*Real.exp (-(p*u^2))| ≤ 1500 := by
    apply (lag_cap m hm (mul_nonneg hp (sq_nonneg u))).trans
    split <;> norm_num
  rw [hermiteSingle,mul_assoc,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (div_nonneg hp Real.pi_pos.le) _)]
  exact (mul_le_mul he hL (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem pair_scaled (i j : Index) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    |hermitePair (widths i.1) (widths j.1*t^2) i.2 j.2 u| ≤ 945000*t^3 := by
  let p := widths i.1
  let q := widths j.1*t^2
  have hp : 0 < p := (width_bounds _).1
  have hq : 0 < q := mul_pos (width_bounds _).1 (sq_pos_of_pos ht)
  have hd : 0 < p+q := by positivity
  have hv : p*q/(p+q) ≤ q := by rw [div_le_iff₀ hd]; nlinarith [sq_nonneg q]
  have h₁ := pow_le_one₀ (n := i.2.val) (div_nonneg hq.le hd.le)
    ((div_le_one hd).mpr (le_add_of_nonneg_left hp.le))
  have h₂ := pow_le_one₀ (n := j.2.val) (div_nonneg hp.le hd.le)
    ((div_le_one hd).mpr (le_add_of_nonneg_right hq.le))
  have hm := mul_le_mul h₁ h₂ (by positivity) zero_le_one
  rw [one_mul] at hm
  unfold hermitePair
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (q/(p+q))^i.2.val*(p/(p+q))^j.2.val by positivity)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
    (single_scaled j.1 ht (by positivity) hv _ (by omega) u)

theorem scaled_global {t : ℝ} (ht : 0 < t) (u : ℝ) :
    scaled t u ≤ 100000000000*t^3 := by
  have h (i : Index) : directCoeff i.1 i.2 * hermiteSingle (widths i.1*t^2) i.2 u ≤
      1/4*(945000*t^3) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    have := (width_bounds i.1).1
    exact mul_le_mul (coeff_small _ _) (single_scaled i.1 ht (by positivity)
      le_rfl _ (by omega) _) (abs_nonneg _) (by norm_num)
  have h' (i j : Index) : gram (some i) (some j) *
      hermitePair (widths i.1) (widths j.1*t^2) i.2 j.2 u ≤ 252*(945000*t^3) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (coeff_gram i j) (pair_scaled i j ht _) (abs_nonneg _) (by norm_num)
  refine (add_le_add (Finset.sum_le_sum (fun i _ => h i))
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h' i j)))).trans ?_
  norm_num [Index,Fintype.card_prod]
  linarith [show 0 ≤ t^3 by positivity]

def delta : ℝ := 1/4294967296

theorem small_floor {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 64) :
    delta^2*1000000 ≤ profile firstKnot knots u := by
  apply profile_floor ordered (show u ∈ Icc 0 64 from ⟨hu.1.le,hu.2⟩)
  · rw [show (0:ℝ) = firstKnot.x by norm_num [firstKnot],at_left ordered]
    norm_num [delta,firstKnot]
  · norm_num [delta,firstKnot,knots,profile,interp]
  · intro b hb h
    simp only [knots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      norm_num [delta]
    norm_num [Set.mem_Icc] at h

theorem small_bound {t u : ℝ} (ht : 0 < t) (hd : t ≤ delta) (hu : u ∈ Ioc (0:ℝ) 64) :
    t*(1-alpha*(1+t)*u) + 2*u*hermiteSum witness t u ≤ 1000000 := by
  rw [contact_split ht]
  have h₁ : 100000000000*t^3 ≤ 1 := by
    have h := pow_le_pow_left₀ ht.le hd 3
    norm_num [delta] at h
    linarith
  have h₂ := mul_le_mul_of_nonneg_left
    (add_le_add (direct_global u) ((scaled_global ht u).trans h₁))
    (show 0 ≤ 2*u by have := hu.1; positivity)
  have ha : 0 < alpha := by norm_num [alpha]
  have h₃ : t*(1-alpha*(1+t)*u) ≤ t :=
    mul_le_of_le_one_right ht.le (sub_le_self _ (by have := hu.1; positivity))
  have h₄ : t ≤ 1 := hd.trans (by norm_num [delta])
  linarith [hu.2]

theorem small_large {t u : ℝ} (ht : 0 < t) (hd : t ≤ delta) (hu : 64 ≤ u) :
    1/u + 2*(hermiteSum witness t u/t) ≤ alpha*(1+t) := by
  rw [contact_split ht]
  have h₁ : 100000000000*t^2 ≤ 1/1000 := by
    have h := pow_le_pow_left₀ ht.le hd 2
    norm_num [delta] at h
    linarith
  have h₂ := add_le_add (direct_tail hu) (scaled_global ht u)
  have h₃ : ((∑ i, directColumn i u)+scaled t u)/t ≤ 1/1000 := by
    rw [div_le_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_right h₁ ht.le]
  have h₄ : 1/u ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) hu
  unfold alpha
  linarith

theorem witness_reduced
    (tail : ∀ t ∈ Icc delta 1, ∀ u ≥ 64, 1/u+2*(scaled t u/t) ≤ alpha*(1+t))
    (cover : ∀ t ∈ Icc delta 1, ∀ u ∈ Ioc (0:ℝ) 64,
      t^2*(t*(1-alpha*(1+t)*u)+value (allTerms witness) t u) ≤
        profile firstKnot knots u+t^6*profile firstKnot knots (t*u)) :
    MellinReducedOK witness alpha (fun u => profile firstKnot knots u/u) := by
  refine pure_radial witness rfl alpha delta 64 1000000 _ ?_ (by norm_num)
    (fun _ ht hd _ hu => small_bound ht.1 hd hu) (fun _ hu => small_floor hu) ?_ ?_
  · exact fun _ hu => profile_nonneg ordered (by simpa [firstKnot] using hu)
  · intro t ht u hu hv
    rcases le_total t delta with hd | hd
    · exact small_large ht.1 hd hv
    rw [contact_split ht.1]
    refine le_trans ?_ (tail t ⟨hd,ht.2⟩ u hv)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_of_nonpos_left (direct_tail hv)) ht.1.le) (by norm_num))
  · intro t ht hd u hu
    rw [base_radial witness (fun _ => rfl) ht.1 u alpha]
    exact cover t ⟨hd,ht.2⟩ u hu

end PerdewSunSchurPSD6Cert.HermiteTaylor
