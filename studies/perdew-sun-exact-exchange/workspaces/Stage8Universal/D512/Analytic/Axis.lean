import Stage8Universal.D512.Analytic.BasisBound

noncomputable section
namespace Stage8Universal.D512.Bernstein
open Stage8Universal.Core Stage8Universal.Bernstein
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def initialU (c : ℤ) := 4*(gridScale:ℤ)^2 - c^2
def initialV (c : ℤ) := 4*(gridScale:ℤ)*c
def initialD (c : ℤ) := 4*(gridScale:ℤ)^2 + c^2

def circleStep (c : ℤ) :=
  Complex.exp (((2*Real.arctan ((c:ℝ)/(2*gridScale)):ℝ):ℂ)*Complex.I)

private theorem circle_components (c : ℤ) :
    (circleStep c).re = (initialU c:ℝ)/initialD c ∧
    (circleStep c).im = (initialV c:ℝ)/initialD c := by
  have h1 (x : ℝ) : Real.cos (2*Real.arctan x) = (1-x^2)/(1+x^2) := by
    rw [Real.cos_two_mul,Real.cos_arctan,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h2 (x : ℝ) : Real.sin (2*Real.arctan x) = (2*x)/(1+x^2) := by
    rw [Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan, ← mul_div_assoc (2:ℝ) x,
      div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity),mul_one]
  unfold circleStep initialU initialV initialD
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,h1,h2]
  push_cast
  have h : (0:ℝ) < gridScale := by norm_num [gridScale]
  constructor <;> field_simp <;> ring

def complexPair (x y : ℤ) : ℂ := (x:ℂ) + (y:ℂ)*Complex.I

private theorem initial_error (c x y : ℤ) :
    ‖complexPair ((x*initialU c-y*initialV c).tdiv (initialD c))
      ((y*initialU c+x*initialV c).tdiv (initialD c)) -
      complexPair x y * circleStep c‖ ≤ 2 := by
  have hd : 0 < initialD c := by
    unfold initialD
    have h : (0:ℤ) < gridScale := by decide +kernel
    positivity
  have hp : (0:ℝ) < initialD c := by exact_mod_cast hd
  have ht (z : ℤ) : |((z.tdiv (initialD c):ℤ):ℝ) - (z:ℝ)/initialD c| ≤ 1 := by
    rw [abs_sub_comm,div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact (trunc_div_error z _ hd).le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  obtain ⟨hr,hi⟩ := circle_components c
  have re (x y : ℤ) : (complexPair x y).re = x := by simp [complexPair]
  have im (x y : ℤ) : (complexPair x y).im = y := by simp [complexPair]
  rw [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, re, im,
    re, im, hr,hi, show (2:ℝ)=1+1 by norm_num]
  apply add_le_add
  · simpa only [Int.cast_sub, Int.cast_mul, sub_div, mul_div_assoc] using
      ht (x*initialU c-y*initialV c)
  · simpa only [Int.cast_add, Int.cast_mul, add_div, mul_div_assoc, add_comm] using
      ht (y*initialU c+x*initialV c)

theorem initial_bound (c : ℤ) (x y : ℕ → ℤ) (h0 : x 0 = 2^79) (g0 : y 0 = 0)
    (hx : ∀ k, x (k+1) = (x k * initialU c - y k * initialV c).tdiv (initialD c))
    (hy : ∀ k, y (k+1) = (y k * initialU c + x k * initialV c).tdiv (initialD c)) (j : ℕ) :
    ‖complexPair (x j) (y j) - 2^79*(circleStep c)^j‖ ≤ 2*(j:ℝ) := by
  have hu : ‖circleStep c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  induction j with
  | zero => norm_num [complexPair,h0,g0]
  | succ j ih =>
    have h := initial_error c (x j) (y j)
    rw [← hx,← hy] at h
    rw [← dist_eq_norm_sub]
    apply (dist_triangle _ (complexPair (x j) (y j)*circleStep c) _).trans
    rw [dist_eq_norm_sub,dist_eq_norm_sub]
    rw [pow_succ (circleStep c),← mul_assoc, ← sub_mul,norm_mul,hu,mul_one,Nat.cast_succ]
    linarith

theorem initial_polynomial (c h : ℤ) (x y : ℕ → ℤ) (h0 : x 0 = 2^79) (g0 : y 0 = 0)
    (hx : ∀ k, x (k+1) = (x k * initialU c - y k * initialV c).tdiv (initialD c))
    (hy : ∀ k, y (k+1) = (y k * initialU c + x k * initialV c).tdiv (initialD c)) (j : ℕ)
    (a b : ℕ → ℤ) (ha : a 0 = x j) (hb : b 0 = y j) :
    ‖angularPolynomial 60 a b 0 - 2^79*Complex.exp ((phase c h j 0:ℂ)*Complex.I)‖ ≤
      2*(j:ℝ) := by
  have hv (f : ℕ → ℤ) : eval 60 f 0 = f 0 := by
    rw [eval, Finset.sum_range_succ']
    simp
  have h1 : angularPolynomial 60 a b 0 = complexPair (x j) (y j) := by
    rw [angularPolynomial,hv,hv,ha,hb]
    simp only [complexPair,Complex.ofReal_intCast]
  have h2 : Complex.exp ((phase c h j 0:ℂ)*Complex.I) = (circleStep c)^j := by
    rw [circleStep, ← Complex.exp_nat_mul]
    congr 1
    unfold phase
    simp only [mul_zero,add_zero]
    push_cast
    ring
  rw [h1,h2]
  exact initial_bound c x y h0 g0 hx hy j

theorem centered {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |2*x-1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem grid_point {a b : ℕ} {c h : ℤ}
    (hc : (c:ℝ)*Q = ((a:ℝ)+b)*gridScale)
    (hh : (h:ℝ)*Q = ((b:ℝ)-a)*gridScale) (x : ℝ) :
    ((c:ℝ)+h*(2*x-1))/(2*gridScale) = pos a b x := by
  have hq : 0 < (Q:ℝ) := by norm_num [Q]
  have hg : 0 < (gridScale:ℝ) := by norm_num [gridScale]
  unfold pos
  field_simp
  linear_combination hc + (2*x-1)*hh

theorem radial_table_of {c : ℤ} {h : ℕ} {z : Box} (f : ℕ → ℕ → ℤ)
    (hc : (c:ℝ)*Q = ((z.r:ℝ)+z.t)*gridScale)
    (hh : (h:ℝ)*Q = ((z.t:ℝ)-z.r)*gridScale)
    (hr : z.r ≤ Q) (ht : z.t ≤ Q)
    (h0 : ∀ t, eval 60 (f 0) t = 2^79)
    (h1 : ∀ t, eval 60 (f 1) t = 2^64*((c:ℝ)+h*t))
    (hs : ∀ i, f (i+2) = radialStep c h (f i) (f (i+1)))
    (hf : ∀ j < 514, ∀ k ≤ 60, |f (2*j) k| ≤ 2^97)
    (g : Table) (hg : ∀ j < 514, Conversion (f (2*j)) (g j))
    (he : ∑ i ∈ Finset.range 1025, (1025-i)*radialCharge 60 h (f (i+1) 60) ≤ 35883151) :
    Radial 512 60 35883151 z g := by
  intro x hx j hj
  let r := pos z.r z.t x
  have hv : ((c:ℝ)+h*(2*x-1))/(2*gridScale) = r := grid_point (h := h) hc (by simpa using hh) x
  have hp : ((c:ℝ)+h*(2*x-1))/gridScale = 2*r := by
    rw [← hv]
    ring
  have hz : |r| ≤ 1 := by
    have hq : (0:ℝ) < Q := by norm_num [Q]
    have hu := sub_nonneg.mpr hx.2
    have hl := hx.1
    unfold r pos
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hq]
    have hr' : (z.r:ℝ) ≤ Q := by exact_mod_cast hr
    have ht' : (z.t:ℝ) ≤ Q := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_left hr' hu,mul_le_mul_of_nonneg_left ht' hl]
  have hv1 : eval 60 (f 1) (2*x-1) = 2^79*r := by
    rw [h1,← hv]
    norm_num [gridScale]
    ring
  apply axis_error_of _ (hf j hj) (hg j hj) hx
  rw [show 2*(j:ℝ) = ((2*j:ℕ):ℝ) by push_cast; rfl]
  cases e : 2*j with
  | zero => simp [h0]
  | succ n =>
    apply (radial_eval f hs (centered hx) hz hp (h0 _) hv1 n).trans
    have hn : n ≤ 1025 := by omega
    apply le_trans (b := ((∑ i ∈ Finset.range 1025,
      (1025-i)*radialCharge 60 h (f (i+1) 60):ℕ):ℝ)) _ (by exact_mod_cast he)
    rw [Nat.cast_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun _ _ _ => by positivity))
    apply Finset.sum_le_sum
    intro i hi
    have := Finset.mem_range.mp hi
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    gcongr

theorem radial_table {c : ℤ} {h : ℕ} {z : Box} (f : ℕ → ℕ → ℤ)
    (hc : (c:ℝ)*Q = ((z.r:ℝ)+z.t)*gridScale)
    (hh : (h:ℝ)*Q = ((z.t:ℝ)-z.r)*gridScale)
    (hr : z.r ≤ Q) (ht : z.t ≤ Q)
    (h0 : ∀ t, eval 60 (f 0) t = 2^79)
    (h1 : ∀ t, eval 60 (f 1) t = 2^64*((c:ℝ)+h*t))
    (hs : ∀ i, f (i+2) = radialStep c h (f i) (f (i+1)))
    (hf : ∀ j < 514, ∀ k ≤ 60, |f (2*j) k| ≤ 2^97)
    (he : ∑ i ∈ Finset.range 1025, (1025-i)*radialCharge 60 h (f (i+1) 60) ≤ 35883151) :
    Radial 512 60 35883151 z (fun j => converted (f (2*j))) :=
  radial_table_of f hc hh hr ht h0 h1 hs hf _ (fun j _ i _ => fixed_error (f (2*j)) i) he

def oriented (inv : Bool) (a : Table) (k : ℕ) : ℕ → ℤ :=
  if inv then fun i => (-1:ℤ)^k * a k i else a k

theorem angular_table_of {c h : ℤ} {z : Box} (a b : Table) (x y : ℕ → ℤ)
    (hc : (c:ℝ)*Q = ((z.u:ℝ)+z.v)*gridScale)
    (hh : (h:ℝ)*Q = ((z.v:ℝ)-z.u)*gridScale)
    (hc' : |(c:ℝ)| ≤ 2*gridScale)
    (h0 : x 0 = 2^79) (g0 : y 0 = 0)
    (hx : ∀ k, x (k+1) = (x k * initialU c - y k * initialV c).tdiv (initialD c))
    (hy : ∀ k, y (k+1) = (y k * initialU c + x k * initialV c).tdiv (initialD c))
    (ha0 : ∀ k < 1026, a k 0 = x (k+1)) (hb0 : ∀ k < 1026, b k 0 = y (k+1))
    (ha : ∀ k < 1026, ∀ i < 60,
      a k (i+1) = angleCoeff c h (k+1:ℕ) i (a k i) (prev (a k) i) (-(b k i)))
    (hb : ∀ k < 1026, ∀ i < 60,
      b k (i+1) = angleCoeff c h (k+1:ℕ) i (b k i) (prev (b k) i) (a k i))
    (hf : ∀ k < 1026, ∀ i ≤ 60, |b k i| ≤ 2^97)
    (g : Table) (hg : ∀ k < 1026, Conversion (b k) (g k))
    (he : ∀ k < 1026, 2*60*(60+1:ℝ) +
      angularRemainder c h (k+1:ℕ) (a k) (b k) 60 / (4*(gridScale:ℝ)^2) + 2*((k+1:ℕ):ℝ) ≤ 9372) :
    Angular 512 60 9372 z (oriented z.inv g) := by
  intro t ht hu k hk u
  have hinit := initial_polynomial c h x y h0 g0 hx hy (k+1) (a k) (b k) (ha0 _ hk) (hb0 _ hk)
  have hangle := angle_eval c h (k+1:ℕ) (a k) (b k) hc' (ha _ hk) (hb _ hk)
    (centered ht) (e := 9372) ((add_le_add le_rfl hinit).trans (by exact_mod_cast he k hk))
  have heq : phase c h (k+1:ℕ) (2*t-1) = ((k+1:ℕ):ℝ)*(2*Real.arctan u) := by
    unfold phase u
    rw [grid_point hc hh]
    ring
  rw [Int.cast_natCast, heq] at hangle
  have hs := axis_error_of _ (hf k hk) (hg k hk) ht _ hangle
  cases z.inv with
  | false => simpa only [oriented,Bool.false_eq_true,↓reduceIte] using hs
  | true =>
    simp only [oriented, ↓reduceIte, reciprocal_sine u hu]
    have hscale : sample 60 58 t (fun i => (-1:ℤ)^k*g k i) =
        (-1:ℝ)^k * sample 60 58 t (g k) := by
      unfold sample
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_div_assoc, value_mul]
    rw [hscale, ← mul_sub,abs_mul,abs_pow, abs_neg,abs_one,one_pow,one_mul]
    exact hs

theorem angular_table {c h : ℤ} {z : Box} (a b : Table) (x y : ℕ → ℤ)
    (hc : (c:ℝ)*Q = ((z.u:ℝ)+z.v)*gridScale)
    (hh : (h:ℝ)*Q = ((z.v:ℝ)-z.u)*gridScale)
    (hc' : |(c:ℝ)| ≤ 2*gridScale)
    (h0 : x 0 = 2^79) (g0 : y 0 = 0)
    (hx : ∀ k, x (k+1) = (x k * initialU c - y k * initialV c).tdiv (initialD c))
    (hy : ∀ k, y (k+1) = (y k * initialU c + x k * initialV c).tdiv (initialD c))
    (ha0 : ∀ k < 1026, a k 0 = x (k+1)) (hb0 : ∀ k < 1026, b k 0 = y (k+1))
    (ha : ∀ k < 1026, ∀ i < 60,
      a k (i+1) = angleCoeff c h (k+1:ℕ) i (a k i) (prev (a k) i) (-(b k i)))
    (hb : ∀ k < 1026, ∀ i < 60,
      b k (i+1) = angleCoeff c h (k+1:ℕ) i (b k i) (prev (b k) i) (a k i))
    (hf : ∀ k < 1026, ∀ i ≤ 60, |b k i| ≤ 2^97)
    (he : ∀ k < 1026, 2*60*(60+1:ℝ) +
      angularRemainder c h (k+1:ℕ) (a k) (b k) 60 / (4*(gridScale:ℝ)^2) + 2*((k+1:ℕ):ℝ) ≤ 9372) :
    Angular 512 60 9372 z (oriented z.inv fun k => converted (b k)) :=
  angular_table_of a b x y hc hh hc' h0 g0 hx hy ha0 hb0 ha hb hf _
    (fun k _ i _ => fixed_error (b k) i) he

end Stage8Universal.D512.Bernstein
