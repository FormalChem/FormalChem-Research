import Mathlib
import Stage8Universal.Core.Rounding
import Stage8Universal.Core.LeafDefs

noncomputable section
namespace Stage8Universal
open Stage8Universal.Core Finset
set_option maxHeartbeats 900000

theorem trunc_div_error (x d : ℤ) (hd : 0 < d) :
    |(x:ℝ) - (d:ℝ) * (x.tdiv d : ℝ)| < (d:ℝ) := by
  have hl := Int.tmod_lt_of_pos x hd
  have hr := Int.tmod_lt_of_pos (-x) hd
  rw [Int.neg_tmod] at hr
  have h : |x - d*x.tdiv d| < d := by
    rw [← Int.tmod_def, abs_lt]
    exact ⟨by omega,hl⟩
  exact_mod_cast h

theorem radial_coeff_error (c h a b prev : ℤ) :
    |(gridScale:ℝ)*((radialCoeff c h a b prev:ℝ)+a) - (c*b+h*prev:ℝ)| ≤ gridScale := by
  have hx := Int.emod_lt_of_pos (c*b+h*prev) (show 0 < (gridScale:ℤ) by decide +kernel)
  have hy := Int.emod_nonneg (c*b+h*prev) (show (gridScale:ℤ) ≠ 0 by decide +kernel)
  have hz : |(gridScale:ℤ)*(radialCoeff c h a b prev + a) - (c*b+h*prev)| ≤ gridScale := by
    unfold radialCoeff
    rw [sub_add_cancel, abs_sub_comm, ← Int.emod_def, abs_of_nonneg hy]
    exact hx.le
  exact_mod_cast hz

def eval (n : ℕ) (b : ℕ → ℤ) (t : ℝ) := ∑ k ∈ range (n+1), (b k:ℝ)*t^k

def prev (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => b k

theorem eval_prev (n : ℕ) (b : ℕ → ℤ) (t : ℝ) :
    eval n (prev b) t = t * (eval n b t - (b n:ℝ)*t^n) := by
  unfold eval
  rw [sum_range_succ' (fun k => (prev b k:ℝ)*t^k), sum_range_succ (fun k => (b k:ℝ)*t^k)]
  simp only [prev, Int.cast_zero, zero_mul, add_zero, add_sub_cancel_right, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem ceil_bound (u d : ℕ) (hd : 0 < d) :
    (u:ℝ) ≤ (d:ℝ) * (((u+d-1)/d : ℕ):ℝ) := by
  have h := Nat.mod_lt (u+d-1) hd
  have e := Nat.mod_add_div (u+d-1) d
  exact_mod_cast (show u ≤ d*((u+d-1)/d) by omega)

def radialStep (c : ℤ) (h : ℕ) (a b : ℕ → ℤ) (k : ℕ) :=
  radialCoeff c h (a k) (b k) (prev b k)

/-- The last-coefficient term is from the actual preceding polynomial.
The estimate controls its residual against the recurrence at the same real point. -/
theorem radial_residual (c : ℤ) (h n : ℕ) (a b : ℕ → ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |eval n (radialStep c h a b) t + eval n a t -
      (c + h*t) / (gridScale:ℝ) * eval n b t| ≤ radialCharge n h (b n) := by
  let r := radialStep c h a b
  have e : |(gridScale:ℝ)*(eval n r t + eval n a t) -
      (c*eval n b t + (h:ℝ)*eval n (prev b) t)| ≤ ((n:ℝ)+1)*gridScale := by
    unfold eval
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_card_nsmul _ _ (gridScale:ℝ) ?_).trans (by simp [nsmul_eq_mul])
    intro k _
    have hr := radial_coeff_error c h (a k) (b k) (prev b k)
    push_cast at hr
    rw [show (gridScale:ℝ)*((r k:ℝ)*t^k + (a k:ℝ)*t^k) -
        (c*((b k:ℝ)*t^k) + (h:ℝ)*((prev b k:ℝ)*t^k)) =
        (gridScale*((r k:ℝ)+a k) - (c*(b k:ℝ)+h*(prev b k:ℝ)))*t^k by ring,
      abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans hr
  rw [eval_prev] at e
  have hq : (0:ℝ) < gridScale := by norm_num [gridScale]
  have bound : |(h:ℝ)*(b n:ℝ)*t^(n+1)| ≤ (gridScale:ℝ) *
      (((h*(b n).natAbs+gridScale-1)/gridScale : ℕ):ℝ) := by
    rw [abs_mul,abs_pow]
    refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have he : ((b n).natAbs:ℝ) = |(b n:ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← he, ← Nat.cast_mul]
    exact ceil_bound _ _ (by decide +kernel)
  unfold radialCharge
  push_cast
  rw [← mul_le_mul_iff_right₀ hq, ← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
  rw [abs_le] at e bound ⊢
  rw [pow_succ] at bound
  unfold r at e
  constructor <;> field_simp <;> linarith only [e.1, e.2, bound.1, bound.2]

def angleResidual (c h j k x p y : ℤ) : ℝ :=
  (4*(gridScale:ℝ)*h*j*y - 2*c*h*k*x - h*h*(k-1:ℝ)*p) -
    (4*(gridScale:ℝ)^2 + (c:ℝ)^2)*(k+1:ℝ)*(angleCoeff c h j k x p y:ℝ)

theorem angle_coeff_error (c h j : ℤ) (k : ℕ) (x p y : ℤ) :
    |angleResidual c h j k x p y| < (4*(gridScale:ℝ)^2 + (c:ℝ)^2)*(k+1:ℝ) := by
  have hq : 0 < (gridScale:ℤ) := by decide +kernel
  have he := trunc_div_error
    (4*(gridScale:ℤ)*h*j*y - 2*c*h*k*x - h*h*((k:ℤ)-1)*p)
    ((4*(gridScale:ℤ)^2 + c^2)*((k:ℤ)+1)) (by positivity)
  unfold angleResidual angleCoeff
  push_cast at he
  exact he

/-- The denominator on the entire cell is at least 4Q². At the centre it is
at most 8Q², so the two truncated divisions at order k cost at most 4(k+1). -/
theorem angle_divisions (c h j : ℤ) (n : ℕ) (x y : ℕ → ℤ)
    (hc : |(c:ℝ)| ≤ 2*gridScale) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ k ∈ range n,
      (|angleResidual c h j k (x k) (prev x k) (-(y k))| +
       |angleResidual c h j k (y k) (prev y k) (x k)|) * |t|^k) /
       (4*(gridScale:ℝ)^2 + (c+h*t:ℝ)^2) ≤ 2*n*(n+1:ℝ) := by
  have hq : (0:ℝ) < gridScale := by norm_num [gridScale]
  have hc' := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hc'
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (b := ∑ k ∈ range n, 4*(k+1:ℝ)*(4*(gridScale:ℝ)^2))
  · refine sum_le_sum fun k _ => ?_
    apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht)).trans
    have h1 := angle_coeff_error c h j k (x k) (prev x k) (-(y k))
    have h2 := angle_coeff_error c h j k (y k) (prev y k) (x k)
    linarith only [h1,h2,mul_le_mul_of_nonneg_right hc' (by positivity : (0:ℝ) ≤ k+1)]
  · have e : (∑ k ∈ range n, 4*(k+1:ℝ)*(4*(gridScale:ℝ)^2)) =
        2*n*(n+1:ℝ)*(4*(gridScale:ℝ)^2) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

end Stage8Universal

namespace Stage8Universal.Bernstein
open Stage8Universal.Core
set_option maxHeartbeats 600000

def mix (x : ℝ) (f : ℕ → ℝ) (k : ℕ) := (1-x)*f k + x*f (k+1)

def value (x : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | n+1 => mix x (value x f n)

theorem commute (x y : ℝ) (f : ℕ → ℝ) (n k : ℕ) :
    mix y (value x f n) k = value x (mix y f) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [value,value]
    rw [show mix y (mix x (value x f n)) k = mix x (mix y (value x f n)) k by unfold mix; ring]
    rw [funext ih]

theorem value_mono {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    {f g : ℕ → ℝ} (n k : ℕ) (h : ∀ i, k ≤ i → i ≤ k+n → f i ≤ g i) :
    value x f n k ≤ value x g n k := by
  induction n generalizing k with
  | zero => exact h k le_rfl le_rfl
  | succ n ih =>
    rw [value,value,mix,mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih k fun i h1 h2 => h i h1 (by omega))
      (sub_nonneg.mpr hx.2)) (mul_le_mul_of_nonneg_left
        (ih (k+1) fun i h1 h2 => h i (by omega) (by omega)) hx.1)

@[simp] theorem zero (x : ℝ) (n k : ℕ) : value x (fun _ => 0) n k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [value,mix,ih]

theorem table_nonneg {a : Table} {m n : ℕ} (ha : nonnegative m n a = true)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ value x (fun i => value y (fun j => (a i j:ℝ)) n 0) m 0 := by
  apply le_trans (zero x m 0).ge
  refine value_mono hx m 0 fun i _ hi => ?_
  apply le_trans (zero y n 0).ge
  refine value_mono hy n 0 fun j _ hj => ?_
  unfold nonnegative at ha
  have hi1 := every_of_lt ha (show i < m+1 by omega)
  have h := every_of_lt hi1 (show j < n+1 by omega)
  exact_mod_cast (of_decide_eq_true h : 0 ≤ a i j)

theorem half_le (f : ℕ → ℤ) (n k : ℕ) :
    (Core.midpoint f n k:ℝ) ≤ value (1/2) (fun j => (f j:ℝ)) n k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Core.midpoint,halve,value,mix]
    have h : (2:ℝ) * (((Core.midpoint f n k + Core.midpoint f n (k+1))/2:ℤ):ℝ) ≤
        (Core.midpoint f n k:ℝ) + Core.midpoint f n (k+1) := by
      exact_mod_cast (show 2*((Core.midpoint f n k + Core.midpoint f n (k+1))/2) ≤
        Core.midpoint f n k + Core.midpoint f n (k+1) by omega)
    linarith only [h,ih k,ih (k+1)]

private theorem left_identity (x : ℝ) (f : ℕ → ℝ) (n i k : ℕ) :
    value x (fun j => value (1/2) f j k) n i =
      value (x/2) (value (1/2) f i) n k := by
  induction n generalizing i k with
  | zero => rfl
  | succ n ih =>
    rw [value,mix,ih,ih,show value (1/2) f (i+1) = mix (1/2) (value (1/2) f i) by rfl,← commute,
      show value (x/2) (value (1/2) f i) (n+1) = mix (x/2) (value (x/2) (value (1/2) f i) n) by rfl]
    unfold mix
    ring

theorem split_left {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (f : ℕ → ℤ) (n : ℕ) :
    value x (fun i => (subdivide n f false i:ℝ)) n 0 ≤ value (x/2) (fun i => (f i:ℝ)) n 0 := by
  exact (value_mono hx n 0 (fun i _ _ => half_le f i 0)).trans_eq
    (left_identity x (fun i => (f i:ℝ)) n 0 0)

theorem value_congr {x : ℝ} {g g' : ℕ → ℝ} (n i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+n → g j = g' j) : value x g n i = value x g' n i := by
  induction n generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ n ih =>
    rw [value,value,mix,mix,ih i (fun j h1 h2 => h j h1 (by omega)),
      ih (i+1) (fun j h1 h2 => h j (by omega) (by omega))]

private theorem right_identity (x : ℝ) (f : ℕ → ℝ) (n i : ℕ) :
    value x (fun j => value (1/2) f (i+n-j) j) n i =
      value ((1+x)/2) f n i := by
  induction n generalizing f i with
  | zero => simp [value]
  | succ n ih =>
    rw [value,mix]
    have h2 : value x (fun j => value (1/2) f (i+(n+1)-j) j) n i =
        value ((1+x)/2) (mix (1/2) f) n i := by
      rw [← ih (mix (1/2) f) i]
      refine value_congr n i fun j _ hj => ?_
      rw [show i+(n+1)-j = (i+n-j)+1 by omega,value,commute]
    rw [h2,show i+(n+1) = i+1+n by omega,ih,← commute,
      show value ((1+x)/2) f (n+1) = mix ((1+x)/2) (value ((1+x)/2) f n) by rfl]
    unfold mix
    ring

theorem split_right {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (f : ℕ → ℤ) (n : ℕ) :
    value x (fun i => (subdivide n f true i:ℝ)) n 0 ≤
      value ((1+x)/2) (fun i => (f i:ℝ)) n 0 := by
  rw [← right_identity x _ n 0, Nat.zero_add]
  exact value_mono hx n 0 (fun i _ _ => half_le f (n-i) i)

end Stage8Universal.Bernstein

namespace Stage8Universal.Bernstein
open Stage8Universal.Core
set_option maxHeartbeats 800000

theorem value_add (x : ℝ) (f g : ℕ → ℝ) (n k : ℕ) :
    value x (fun j => f j + g j) n k = value x f n k + value x g n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [value,value,value,mix,mix,mix,ih,ih]
    ring

theorem value_mul (x c : ℝ) (f : ℕ → ℝ) (n k : ℕ) :
    value x (fun j => c * f j) n k = c * value x f n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [value,value,mix,mix,ih,ih]
    ring

def lin (n : ℕ) (l r : ℝ) (f : ℕ → ℝ) (j : ℕ) :=
  ((n:ℝ)+1-j)*l*f j + (j:ℝ)*r*f (j-1)

theorem linear_identity (x l r : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    value x (lin n l r f) (n+1) 0 = ((n:ℝ)+1)*((1-x)*l+x*r)*value x f n 0 := by
  induction n generalizing f with
  | zero => simp [value, mix,lin]; ring
  | succ n ih =>
    have he : mix x (lin (n+1) l r f) = fun j =>
        lin n l r (mix x f) j + ((1-x)*l+x*r)*f j := by
      funext j
      cases j <;> simp [mix,lin] <;> ring
    rw [value,commute,he,value_add,value_mul,ih,← commute,show value x f (n+1) = mix x (value x f n) by rfl]
    push_cast
    ring

theorem linear_lower {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (l r d : ℤ) (hd : 0 < d) (f : ℕ → ℤ) (n : ℕ) :
    value x (fun i => (linear n l r d f i:ℝ)) (n+1) 0 ≤
      ((1-x)*l+x*r)/d * value x (fun i => (f i:ℝ)) n 0 := by
  let F (i : ℕ) := (f i:ℝ)
  have he (i : ℕ) (hi : i ≤ n+1) :
      (linearNum n l r f i:ℝ) = lin n l r F i := by
    unfold linearNum lin F
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_sub hi]
    cases i <;> simp [atPrev]
  have h : (0:ℝ) < ((n:ℝ)+1)*d := by positivity
  rw [← mul_le_mul_iff_right₀ h, ← value_mul]
  have e : ((n:ℝ)+1)*d * (((1-x)*l+x*r)/d * value x F n 0) =
      value x (lin n l r F) (n+1) 0 := by
    rw [linear_identity]
    field_simp
  rw [e]
  refine value_mono hx _ _ fun i _ hi => ?_
  rw [← he i (by omega)]
  have hh := Int.ediv_mul_le (linearNum n l r f i)
    (show ((n+1:ℕ):ℤ)*d ≠ 0 by positivity)
  rw [mul_comm] at hh
  unfold linear
  exact_mod_cast hh

end Stage8Universal.Bernstein

namespace Stage8Universal
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 800000

/-- A residual in the Chebyshev recurrence at index i contributes at most
(n-i) times its magnitude to the error at index n+1. -/
theorem recurrence_bound (e r : ℕ → ℝ) {x : ℝ} (hx : |x| ≤ 1) (h0 : e 0 = 0)
    (h1 : e 1 = 0) (hr : ∀ i, |e (i+2) - 2*x*e (i+1) + e i| ≤ r i) (n : ℕ) :
    |e (n+1)| ≤ ∑ i ∈ range n, ((n:ℝ)-i)*r i := by
  let z : ℂ := x + Real.sqrt (1-x^2)*Complex.I
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,one_pow] at hx'
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp [z,← pow_two,Real.sq_sqrt (sub_nonneg.mpr hx')]
  have hs : z + conj z = 2*x := by simp [z]; ring
  have hp : z * conj z = 1 := by simp [Complex.mul_conj',hz]
  let v (i : ℕ) : ℂ := e (i+1) - z*e i
  have hv (i : ℕ) : ‖v i‖ ≤ ∑ j ∈ range i, r j := by
    induction i with
    | zero => simp [v,h0,h1]
    | succ i ih =>
      have he : v (i+1) = conj z * v i + ((e (i+2)-2*x*e (i+1)+e i:ℝ):ℂ) := by
        unfold v
        push_cast
        linear_combination -(e (i+1):ℂ) * hs + (e i:ℂ) * hp
      rw [he,sum_range_succ]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_conj,hz,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add ih (hr i)
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    have he : (e (n+2):ℂ) = z * e (n+1) + v (n+1) := by unfold v; ring
    rw [← Real.norm_eq_abs,← Complex.norm_real, he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (add_le_add ih (hv (n+1))).trans
    rw [sum_range_succ r, sum_range_succ (fun i => (((n+1:ℕ):ℝ)-i)*r i),← add_assoc,
      ← sum_add_distrib, Nat.cast_succ, add_sub_cancel_left, one_mul]
    exact le_of_eq (congrArg (· + r n) (sum_congr rfl fun _ _ => by ring))

end Stage8Universal

namespace Stage8Universal
open Set
set_option maxHeartbeats 800000

def phase (c h j t : ℝ) := 2*j*Real.arctan ((c+h*t)/(2*Core.gridScale))

def angularVelocity (c h j t : ℝ) :=
  4*Core.gridScale*h*j / (4*(Core.gridScale:ℝ)^2 + (c+h*t)^2)

theorem phase_deriv (c h j t : ℝ) :
    HasDerivAt (phase c h j) (angularVelocity c h j t) t := by
  have hq : (0:ℝ) < Core.gridScale := by norm_num [Core.gridScale]
  have he := ((((hasDerivAt_id' t).const_mul h).const_add c).div_const (2*(Core.gridScale:ℝ))).arctan
  convert! he.const_mul (2*j) using 1
  unfold angularVelocity
  field_simp
  ring

/-- Removing the exact phase makes the error derivative the rotated ODE
residual. The estimate is uniform in the frequency. -/
theorem angle_stability (c h j : ℝ) (p dp : ℝ → ℂ) (A : ℂ) (E : ℝ)
    (hp : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt p (dp t) t)
    (hE : ∀ t ∈ Icc (-1:ℝ) 1,
      ‖dp t - p t * angularVelocity c h j t * Complex.I‖ ≤ E)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖p t - A * Complex.exp ((phase c h j t:ℂ) * Complex.I)‖ ≤
      E + ‖p 0 - A * Complex.exp ((phase c h j 0:ℂ) * Complex.I)‖ := by
  let rot (s : ℝ) := Complex.exp ((phase c h j s:ℂ)*Complex.I)
  let f (s : ℝ) := p s * (rot s)⁻¹
  let df (s : ℝ) := (dp s - p s * angularVelocity c h j s * Complex.I) * (rot s)⁻¹
  have hn (s) : ‖(rot s)⁻¹‖ = 1 := by unfold rot; rw [norm_inv, Complex.norm_exp_ofReal_mul_I,inv_one]
  have hd (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : HasDerivWithinAt f (df s) (Icc (-1:ℝ) 1) s := by
    apply HasDerivAt.hasDerivWithinAt
    have hder := (((phase_deriv c h j s).ofReal_comp.mul_const Complex.I).neg).cexp
    convert! (hp s hs).mul hder using 1
    · funext u; simp [f,rot,Complex.exp_neg]
    · simp only [df,rot,Pi.neg_apply,Complex.exp_neg]
      ring
  have hd' (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : ‖df s‖ ≤ E := by
    unfold df; rw [norm_mul,hn,mul_one]
    exact hE s hs
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by simp
  have h1 := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hd'
    h0 (abs_le.mp ht)
  rw [sub_zero,Real.norm_eq_abs] at h1
  have eq (s : ℝ) : ‖p s - A * rot s‖ = ‖f s - A‖ := by
    have hz : rot s ≠ 0 := Complex.exp_ne_zero _
    rw [show f s - A = (p s - A * rot s)*(rot s)⁻¹ by
      rw [sub_mul, mul_inv_cancel_right₀ hz],norm_mul,hn,mul_one]
  rw [eq,eq]
  rw [show f t - A = f t - f 0 + (f 0 - A) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    (h1.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hd' 0 h0)) ht)) le_rfl)

end Stage8Universal

namespace Stage8Universal
open Finset Stage8Universal.Core
set_option maxHeartbeats 1200000

def derivative (n : ℕ) (x : ℕ → ℤ) (t : ℝ) :=
  ∑ k ∈ range n, ((k:ℝ)+1)*(x (k+1):ℝ)*t^k

theorem eval_derivative (n : ℕ) (x : ℕ → ℤ) (t : ℝ) :
    HasDerivAt (eval n x) (derivative n x t) t := by
  induction n with
  | zero =>
    unfold eval
    simpa [eval,derivative] using (hasDerivAt_const t (x 0:ℝ))
  | succ n ih =>
    have e : eval (n+1) x = fun y => eval n x y + (x (n+1):ℝ)*y^(n+1) := by
      funext y
      exact sum_range_succ _ _
    rw [e]
    convert! ih.add (((hasDerivAt_id' t).pow (n+1)).const_mul (x (n+1):ℝ)) using 1
    unfold derivative
    rw [sum_range_succ]
    push_cast
    ring

def defect (a b c w : ℝ) (x y : ℕ → ℤ) (k : ℕ) : ℝ :=
  b*k*(x k:ℝ) + c*(k-1:ℝ)*(prev x k:ℝ) + w*(y k:ℝ) + a*(k+1:ℝ)*(x (k+1):ℝ)

def tailDefect (b c w : ℝ) (x y : ℕ → ℤ) (n : ℕ) : ℝ :=
  b*n*(x n:ℝ) + c*(n-1:ℝ)*(prev x n:ℝ) + w*(y n:ℝ)

theorem defect_eq (a b c w : ℝ) (x y : ℕ → ℤ) (n : ℕ) (t : ℝ) :
    (a + b*t + c*t^2)*derivative n x t + w * eval n y t =
      (∑ k ∈ range n, defect a b c w x y k*t^k) +
      tailDefect b c w x y n * t^n + c*n*(x n:ℝ)*t^(n+1) := by
  induction n with
  | zero => simp [eval, derivative,tailDefect,prev]
  | succ n ih =>
    have he : eval (n+1) y t = eval n y t + (y (n+1):ℝ)*t^(n+1) := sum_range_succ _ _
    have hd : derivative (n+1) x t = derivative n x t + (n+1:ℝ)*(x (n+1):ℝ)*t^n :=
      sum_range_succ _ _
    rw [he,hd,sum_range_succ]
    unfold tailDefect at ih ⊢
    simp only [prev,defect,Nat.cast_add,Nat.cast_one,pow_succ] at ih ⊢
    linear_combination ih

def centre (c : ℤ) := 4*(gridScale:ℝ)^2+(c:ℝ)^2
def speed (h j : ℤ) := 4*(gridScale:ℝ)*h*j
def angularDen (c h : ℤ) (t : ℝ) := 4*(gridScale:ℝ)^2+(c+h*t:ℝ)^2

def angularRemainder (c h j : ℤ) (x y : ℕ → ℤ) (n : ℕ) :=
  |tailDefect (2*c*h) ((h:ℝ)^2) (speed h j) x y n| +
  |tailDefect (2*c*h) ((h:ℝ)^2) (-(speed h j)) y x n| +
  (h:ℝ)^2*(n:ℝ)*(|(x n:ℝ)|+|(y n:ℝ)|)

theorem component_error (c h j : ℤ) (x y : ℕ → ℤ) (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |angularDen c h t * derivative n x t + speed h j * eval n y t| ≤
      (∑ k ∈ range n, |defect (centre c) (2*c*h) ((h:ℝ)^2) (speed h j) x y k| * |t|^k) +
      |tailDefect (2*c*h) ((h:ℝ)^2) (speed h j) x y n| + (h:ℝ)^2*n*|(x n:ℝ)| := by
  rw [show angularDen c h t = centre c + 2*c*h*t + (h:ℝ)^2*t^2 by unfold angularDen centre; ring,
    defect_eq]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · simpa only [abs_mul,abs_pow] using (abs_sum_le_sum_abs
        (fun k => defect (centre c) (2*c*h) ((h:ℝ)^2) (speed h j) x y k * t^k) (range n))
    · rw [abs_mul,abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  · rw [abs_mul,abs_pow]
    apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (h:ℝ)^2*n by positivity)]

end Stage8Universal

namespace Stage8Universal
open Finset Stage8Universal.Core
set_option maxHeartbeats 1500000

theorem angular_residual (c h j : ℤ) (x y : ℕ → ℤ) (n : ℕ)
    (hc : |(c:ℝ)| ≤ 2*gridScale)
    (hx : ∀ k < n, x (k+1) = angleCoeff c h j k (x k) (prev x k) (-(y k)))
    (hy : ∀ k < n, y (k+1) = angleCoeff c h j k (y k) (prev y k) (x k))
    {t : ℝ} (ht : |t| ≤ 1) :
    (|angularDen c h t * derivative n x t + speed h j * eval n y t| +
     |angularDen c h t * derivative n y t - speed h j * eval n x t|) /
        angularDen c h t ≤ 2*n*(n+1:ℝ) + angularRemainder c h j x y n / (4*(gridScale:ℝ)^2) := by
  have hq : (0:ℝ) < gridScale := by norm_num [gridScale]
  have hl : 4*(gridScale:ℝ)^2 ≤ angularDen c h t :=
    le_add_of_nonneg_right (sq_nonneg _)
  have hd : 0 < angularDen c h t := lt_of_lt_of_le (by positivity) hl
  have e1 (k : ℕ) (hk : k ∈ range n) :
      |defect (centre c) (2*c*h) ((h:ℝ)^2) (speed h j) x y k| =
      |angleResidual c h j k (x k) (prev x k) (-(y k))| := by
    unfold defect centre speed angleResidual
    rw [hx k (mem_range.mp hk),Int.cast_neg,← abs_neg (4 * _ * _ * _ * _ - _ - _ - _)]
    congr 1; simp only [Int.cast_natCast]; ring
  have e2 (k : ℕ) (hk : k ∈ range n) :
      |defect (centre c) (2*c*h) ((h:ℝ)^2) (speed h (-j)) y x k| =
      |angleResidual c h j k (y k) (prev y k) (x k)| := by
    unfold defect centre speed angleResidual
    rw [hy k (mem_range.mp hk),Int.cast_neg,← abs_neg (4 * _ * _ * _ * _ - _ - _ - _)]
    congr 1; simp only [Int.cast_natCast]; ring
  have h1 := component_error c h j x y n ht
  have h2 := component_error c h (-j) y x n ht
  have eh : speed h (-j) = - speed h j := by unfold speed; rw [Int.cast_neg,mul_neg]
  have h3 := angle_divisions c h j n x y hc ht
  let dx := ∑ k ∈ range n, |defect (centre c) (2*c*h) ((h:ℝ)^2) (speed h j) x y k| * |t|^k
  let dy := ∑ k ∈ range n, |defect (centre c) (2*c*h) ((h:ℝ)^2) (speed h (-j)) y x k| * |t|^k
  have h4 : (dx+dy) / angularDen c h t ≤ 2*n*(n+1:ℝ) := by
    unfold dx dy
    rw [← sum_add_distrib]
    refine le_trans (le_of_eq ?_) h3
    congr 1
    exact sum_congr rfl fun k hk => by rw [e1 k hk,e2 k hk,add_mul]
  have ha : 0 ≤ angularRemainder c h j x y n := by unfold angularRemainder; positivity
  apply le_trans _ (add_le_add h4 (div_le_div_of_nonneg_left ha (by positivity) hl))
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  unfold dx dy angularRemainder
  rw [eh,neg_mul,← sub_eq_add_neg] at h2
  rw [eh]
  linarith only [h1,h2]

end Stage8Universal

namespace Stage8Universal
open Stage8Universal.Core
set_option maxHeartbeats 1500000

def angularPolynomial (n : ℕ) (x y : ℕ → ℤ) (t : ℝ) :=
  (eval n x t:ℂ) + (eval n y t:ℂ)*Complex.I

theorem angular_error (c h j : ℤ) (x y : ℕ → ℤ) (n : ℕ)
    (hc : |(c:ℝ)| ≤ 2*gridScale)
    (hx : ∀ k < n, x (k+1) = angleCoeff c h j k (x k) (prev x k) (-(y k)))
    (hy : ∀ k < n, y (k+1) = angleCoeff c h j k (y k) (prev y k) (x k))
    {t : ℝ} (ht : |t| ≤ 1) (A : ℂ) :
    ‖angularPolynomial n x y t - A * Complex.exp ((phase c h j t:ℂ)*Complex.I)‖ ≤
      2*n*(n+1:ℝ) + angularRemainder c h j x y n / (4*(gridScale:ℝ)^2) +
      ‖angularPolynomial n x y 0 - A * Complex.exp ((phase c h j 0:ℂ)*Complex.I)‖ := by
  let p := angularPolynomial n x y
  let dp (t : ℝ) := (derivative n x t:ℂ) + (derivative n y t:ℂ)*Complex.I
  refine angle_stability c h j p dp A _ ?_ ?_ ht
  · exact fun s _ => (eval_derivative n x s).ofReal_comp.add
      ((eval_derivative n y s).ofReal_comp.mul_const Complex.I)
  intro s hs
  have hq : (0:ℝ) < gridScale := by norm_num [gridScale]
  have hd : 0 < angularDen c h s := by unfold angularDen; positivity
  apply le_trans _ (angular_residual c h j x y n hc hx hy (abs_le.mpr hs))
  rw [le_div_iff₀ hd, ← Real.norm_of_nonneg hd.le, ← Complex.norm_real, ← norm_mul]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have ev : angularVelocity c h j s = speed h j / angularDen c h s := rfl
  simp only [p,dp,angularPolynomial,ev,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_one,mul_zero,Complex.norm_real,Real.norm_of_nonneg hd.le,add_zero,zero_add,sub_zero,zero_sub]
  apply le_of_eq
  congr 2 <;> field_simp
  ring

end Stage8Universal

namespace Stage8Universal.Bernstein
open Stage8Universal.Core
set_option maxHeartbeats 1000000

theorem average_const (x c : ℝ) (n i : ℕ) :
    value x (fun _ => c) n i = c := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [value,mix,ih,ih]; ring

theorem value_affine (x c d : ℝ) (f : ℕ → ℝ) (n i : ℕ) :
    value x (fun j => c*f j + d) n i = c*value x f n i + d := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [value,mix,ih,ih,value,mix]; ring

theorem mix_rows (x y : ℝ) (f g : ℕ → ℝ) (n i : ℕ) :
    value x (fun j => (1-y)*f j + y*g j) n i =
      (1-y)*value x f n i + y*value x g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [value,mix,ih,ih,value,value,mix,mix]; ring

theorem axes_commute (x y : ℝ) (f : ℕ → ℕ → ℝ) (m n i j : ℕ) :
    value x (fun a => value y (f a) n j) m i =
      value y (fun b => value x (fun a => f a b) m i) n j := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [value,mix,ih,ih]
    exact (mix_rows y x (fun b => value x (fun a => f a b) m i)
      (fun b => value x (fun a => f a b) m (i+1)) n j).symm

def pos (l r : ℕ) (x : ℝ) := ((1-x)*l+x*r)/Q

def atRow (n : ℕ) (x : ℝ) (a : ℕ → ℤ) :=
  value x (fun i => (a i:ℝ)) n 0

def surface (m n : ℕ) (x y : ℝ) (a : Table) :=
  value x (fun i => atRow n y (a i)) m 0

theorem negative_row (n err r t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (a : ℕ → ℤ) :
    atRow (n+2) x (linear (n+1) (Q+(r:ℤ)) (Q+(t:ℤ)) Q
      (linear n (Q-(r:ℤ)) (Q-(t:ℤ)) Q (fun i => -(a i+B+err)))) ≤
      -(1-pos r t x ^ 2) * (atRow n x a + B + err) := by
  have hq : (0:ℤ) < Q := by decide +kernel
  have hl : 0 ≤ pos r t x :=
    div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (by positivity))
      (mul_nonneg hx.1 (by positivity))) (by positivity)
  have hp : (0:ℝ) < Q := by norm_num [Q]
  apply (linear_lower hx _ _ _ hq _ (n+1)).trans
  have he : ∀ i, ((-(a i+B+err:ℤ)):ℝ) = (-1:ℝ)*(a i:ℝ) + (-(B:ℝ)-err) := by
    intro i; push_cast; ring
  have h1 := linear_lower hx (Q-(r:ℤ)) (Q-(t:ℤ)) Q hq (fun i => -(a i+B+err)) n
  simp only [Int.cast_neg] at h1
  rw [funext he,value_affine] at h1
  push_cast at h1 ⊢
  rw [show ((1-x)*((Q:ℝ)+r)+x*(Q+t:ℝ))/(Q:ℝ) = 1+pos r t x by
    unfold pos; field_simp; ring]
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+pos r t x)).trans
  unfold pos atRow
  exact le_of_eq (by field_simp; ring)

def finish (n l r u v : ℕ) (a : ℕ → ℤ) (j : ℕ) :=
  (3*linearNum n l r a j + 2*(B:ℤ)*((n+1-j)*u+j*v:ℕ)) / (3*(((n+1)*Q:ℕ):ℤ))

theorem finish_le (n l r u v : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (a : ℕ → ℤ) :
    atRow (n+1) x (finish n l r u v a) ≤
      pos l r x * atRow n x a + 2*B/3*pos u v x := by
  let w := (3:ℝ)*((n:ℝ)+1)*Q
  have hw : 0 < w := by unfold w Q; positivity
  have e (j : ℕ) (hj : j ≤ n+1) :
      w * (finish n l r u v a j:ℝ) ≤
        3*lin n l r (fun k => (a k:ℝ)) j + 2*(B:ℝ)*lin n u v (fun _ => 1) j := by
    have hm := Int.ediv_mul_le (3*linearNum n l r a j + 2*(B:ℤ)*((n+1-j)*u+j*v:ℕ))
      (show 3*(((n+1)*Q:ℕ):ℤ) ≠ 0 by unfold Q; positivity)
    rw [mul_comm] at hm
    have he : w * (finish n l r u v a j:ℝ) ≤ 3*(linearNum n l r a j:ℝ) +
        2*(B:ℝ)*(((n+1-j)*u+j*v:ℕ):ℝ) := by
      have h := Int.cast_le (R := ℝ) |>.mpr hm
      unfold finish
      push_cast at h
      unfold w
      push_cast
      linarith only [h]
    refine he.trans (le_of_eq ?_)
    unfold lin linearNum
    push_cast [Nat.cast_sub hj]
    cases j <;> simp [atPrev]
  rw [← mul_le_mul_iff_right₀ hw]
  unfold atRow
  rw [← value_mul]
  apply (value_mono hx (n+1) 0 (fun j _ hj => e j (by omega))).trans
  rw [value_add,value_mul,value_mul,linear_identity,linear_identity,average_const]
  unfold w pos
  have hq : (0:ℝ) < Q := by norm_num [Q]
  exact le_of_eq (by field_simp)

def negative (n err : ℕ) (b : Box) (g : Table) (i j : ℕ) : ℤ :=
  linear (n+1) (Q+(b.r:ℤ)) (Q+(b.t:ℤ)) Q
    (linear n (Q-(b.r:ℤ)) (Q-(b.t:ℤ)) Q (fun k => -(g k j+B+err))) i

theorem negative_le (n err : ℕ) (b : Box) (g : Table) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    surface (n+2) n x y (negative n err b g) ≤
    -(1-pos b.r b.t x ^ 2) * (surface n n x y g + B + err) := by
  unfold surface atRow
  rw [axes_commute x y (fun i j => (negative n err b g i j:ℝ)),
    axes_commute x y (fun i j => (g i j:ℝ))]
  let a := -(1-pos b.r b.t x ^ 2)
  let f (j : ℕ) := atRow n x (fun i => g i j)
  have he (j : ℕ) : atRow (n+2) x (fun i => negative n err b g i j) ≤
      a*f j + a*(B+err:ℝ) := by
    apply (negative_row n err b.r b.t hx (fun i => g i j)).trans
    unfold a f
    exact le_of_eq (by ring)
  refine (value_mono hy n 0 fun j _ _ => he j).trans ?_
  rw [value_affine]
  unfold a f atRow
  exact le_of_eq (by ring)

theorem base_row (n err : ℕ) (b : Box) (g : Table) (i : ℕ)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    atRow (n+1) y (base n err b g i) ≤
      pos (if b.inv then b.u else Q) (if b.inv then b.v else Q) y *
        atRow n y (negative n err b g i) +
      2*B/3*pos (if b.inv then Q else b.u) (if b.inv then Q else b.v) y := by
  apply le_trans _ (finish_le n _ _ _ _ hy _)
  refine value_mono hy _ _ fun j _ hj => le_of_eq ?_
  have hq : (n+1-j)*Q+j*Q = (n+1)*Q := by
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
  cases b with
  | mk r t u v inv =>
    cases inv <;> simp only [base,finish,Bool.false_eq_true,↓reduceIte,hq] <;> rfl

theorem base_le (n err : ℕ) (b : Box) (g : Table) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    surface (n+2) (n+1) x y (base n err b g) ≤
      2*B/3*(if b.inv then 1 else pos b.u b.v y) -
        (if b.inv then pos b.u b.v y else 1) * (1-pos b.r b.t x ^ 2) *
          (surface n n x y g + B + err) := by
  apply (value_mono hx (n+2) 0 fun i _ _ => base_row n err b g i hy).trans
  rw [value_affine]
  have he : pos Q Q y = 1 := by
    have : (0:ℝ) < Q := by norm_num [Q]
    unfold pos; field_simp; ring
  have hn := negative_le n err b g hx hy
  have hu : 0 ≤ pos b.u b.v y := div_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) (by positivity))
      (mul_nonneg hy.1 (by positivity))) (by positivity)
  have hm := mul_le_mul_of_nonneg_left hn hu
  unfold surface at hn hm ⊢
  cases h : b.inv <;> simp only [Bool.false_eq_true,↓reduceIte,he] <;> linarith only [hn,hm]

end Stage8Universal.Bernstein

namespace Stage8Universal.Bernstein
open Finset Stage8Universal.Core
set_option maxHeartbeats 1100000

def liftRow (n d : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  ∑ k ∈ range (d+1), (i.choose k:ℝ) * (n-i).choose (d-k) * a k

private theorem common (m k : ℕ) :
    (m:ℝ)*((m-1).choose k:ℝ) = ((m:ℝ)-k)*m.choose k := by
  rcases lt_or_ge m k with h|h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : m-1 < k)]
    simp
  cases m with
  | zero => have := Nat.eq_zero_of_le_zero h; subst k; simp
  | succ m =>
    have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq m k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at e
    rw [Nat.succ_sub_one, mul_comm, e, mul_comm]

theorem lift_eq (n d : ℕ) (a : ℕ → ℝ) (i : ℕ) (hi : i ≤ n+1) :
    lin n 1 1 (liftRow n d a) i = ((n:ℝ)+1-d)*liftRow (n+1) d a i := by
  unfold lin liftRow
  rw [mul_one,mul_one,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have e1 := common (n+1-i) (d-k)
  rw [show n+1-i-1=n-i by omega,Nat.cast_sub hi,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by have := mem_range.mp hk; omega : k ≤ d)] at e1
  have e2 := common i k
  have ee : (i:ℝ)*((i-1).choose k:ℝ)*((n-(i-1)).choose (d-k):ℝ) =
      ((i:ℝ)-k)*(i.choose k:ℝ)*((n+1-i).choose (d-k):ℝ) := by
    rw [← e2]
    cases i <;> simp
  linear_combination (i.choose k:ℝ) * a k * e1 + a k * ee

theorem lift_self (d : ℕ) (a : ℕ → ℝ) (i : ℕ) (hi : i ≤ d) :
    liftRow d d a i = a i := by
  unfold liftRow
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp
  intro k hk hne
  rcases lt_or_gt_of_ne hne with h|h
  · rw [Nat.choose_eq_zero_of_lt (show d-i < d-k by omega)]
    simp
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

theorem lift_value (n d : ℕ) (a : ℕ → ℝ) (x : ℝ) (hn : d ≤ n) :
    value x (liftRow n d a) n 0 = (n.choose d:ℝ)*value x a d 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.choose_self,Nat.cast_one,one_mul]
    exact value_congr _ _ fun i _ hi => lift_self d a i (by omega)
  | succ n hn ih =>
    have h := linear_identity x 1 1 (liftRow n d a) n
    rw [value_congr (n+1) 0 (g' := fun i => ((n:ℝ)+1-d)*liftRow (n+1) d a i)
      (fun i _ hi => lift_eq n d a i (by omega)),value_mul,ih] at h
    have he := common (n+1) d
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at he
    apply mul_left_cancel₀ (show (n:ℝ)+1-d ≠ 0 by
      have := Nat.cast_le (α := ℝ) |>.mpr hn; linarith)
    linear_combination h + value x a d 0 * he

private theorem binom_eq {n k : ℕ} (h : k ≤ n) : binom n k = n.choose k := by
  have e (m : ℕ) : fac m = m.factorial := by
    induction m with
    | zero => rfl
    | succ m ih => rw [fac, Nat.factorial_succ, ih]
  simp only [binom,e,Nat.choose_eq_factorial_div_factorial h]

theorem elevate_eq (n d : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    (elevateSum n d a i (d+1):ℝ) = liftRow n d (fun j => (a j:ℝ)) i := by
  have e (m : ℕ) : (elevateSum n d a i m:ℝ) =
      ∑ k ∈ range m, (i.choose k:ℝ) * ((n-i).choose (d-k):ℝ) * a k := by
    induction m with
    | zero => simp [elevateSum]
    | succ m ih =>
      rw [elevateSum,Int.cast_add,ih, sum_range_succ,add_comm]
      congr 1
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      split
      next h => rw [binom_eq h.1,binom_eq h.2]; push_cast; rfl
      next h =>
        rcases not_and_or.mp h with h|h
        · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
        · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  exact e (d+1)

end Stage8Universal.Bernstein

namespace Stage8Universal.Bernstein
open Stage8Universal.Core
set_option maxHeartbeats 1200000

theorem elevate_lower (n d : ℕ) (a : ℕ → ℤ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hd : d ≤ n) :
    atRow n x (fun i => elevateSum n d a i (d+1) / (binom n d:ℤ)) ≤ atRow d x a := by
  have h := Nat.choose_pos hd
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < n.choose d by positivity)]
  unfold atRow
  rw [← value_mul,← lift_value n d _ x hd]
  refine value_mono hx _ _ fun i _ _ => ?_
  rw [← elevate_eq,binom_eq hd]
  have he := Int.ediv_mul_le (elevateSum n d a i (d+1)) (show (n.choose d:ℤ) ≠ 0 by positivity)
  rw [mul_comm] at he
  exact_mod_cast he

def factor (b : Box) (y : ℝ) := ((1-y)*b.u+y*b.v)/(b.v:ℝ)

theorem factor_nn (b : Box) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) : 0 ≤ factor b y :=
  div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) (by positivity))
    (mul_nonneg hy.1 (by positivity))) (by positivity)

theorem clear_le (n k : ℕ) (b : Box) (a : ℕ → ℤ) (hv : 0 < b.v)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    atRow (n+k) y (clearDirect n b a k) ≤ (factor b y)^k * atRow n y a := by
  induction k with
  | zero => simp [clearDirect]
  | succ k ih =>
    rw [clearDirect,Nat.add_succ,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (factor_nn b hy))
    have h := linear_lower hy b.u b.v b.v (by positivity) (clearDirect n b a k) (n+k)
    push_cast at h
    exact h

theorem compare_row (s d : ℕ) (f h : ℕ → ℤ) (hd : d ≤ s)
    (hc : ∀ j ≤ s, 0 ≤ f j * (binom s d:ℤ) + elevateSum s d h j (d+1))
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    -(atRow d y h) ≤ atRow s y f := by
  have hp : (0:ℝ) < s.choose d := by exact_mod_cast Nat.choose_pos hd
  rw [← mul_le_mul_iff_right₀ hp,mul_neg]
  unfold atRow
  rw [← lift_value _ _ _ y hd, ← value_mul (c := (s.choose d:ℝ)),
    show -value y (liftRow s d (fun i => (h i:ℝ))) s 0 =
      value y (fun j => -1*liftRow s d (fun i => (h i:ℝ)) j) s 0 by rw [value_mul,neg_one_mul]]
  refine value_mono hy _ _ fun j _ hj => ?_
  rw [neg_one_mul,← elevate_eq,mul_comm]
  have e := hc j (by omega)
  rw [binom_eq hd,← neg_le_iff_add_nonneg] at e
  exact_mod_cast e

theorem compare_le (n : ℕ) (b : Box) (a h : Table)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hc : compareProfile n b a h = true) :
    0 ≤ factor b y ^ (if b.inv then 0 else 8) * surface (n+2) (n+1) x y a +
      surface 10 (if b.inv then 9 else 8) x y h := by
  let r := n+2
  let k := if b.inv then 0 else 8
  let s := n+1+k
  let d := if b.inv then 9 else 8
  let g (i j : ℕ) := elevateSum r 10 (fun l => h l j) i 11 / (binom r 10:ℤ)
  simp only [compareProfile, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hr,hd,hv⟩,hn⟩ := hc
  unfold nonnegative at hn
  have lo (i : ℕ) (hi : i ≤ r) :
      -(atRow d y (g i)) ≤ factor b y^k * atRow (n+1) y (a i) := by
    apply le_trans _ (clear_le (n+1) k b (a i) hv hy)
    apply compare_row s d _ _ hd _ hy
    intro j hj
    have h1 := every_of_lt hn (Nat.lt_succ_of_le hi)
    exact of_decide_eq_true (every_of_lt h1 (Nat.lt_succ_of_le hj))
  have hi : surface r d x y g ≤ surface 10 d x y h := by
    unfold surface atRow
    rw [axes_commute x y (fun i j => (g i j:ℝ)),axes_commute x y (fun i j => (h i j:ℝ))]
    exact value_mono hy _ _ fun j _ _ => elevate_lower r 10 (fun i => h i j) hx hr
  rw [← neg_le_iff_add_nonneg]
  apply le_trans (neg_le_neg hi)
  unfold surface
  rw [← neg_one_mul,← value_mul,← value_mul]
  exact value_mono hx r 0 fun i _ hi => by rw [neg_one_mul]; exact lo i (by omega)

end Stage8Universal.Bernstein

namespace Stage8Universal.Bernstein
open Stage8Universal.Core

def half (right : Bool) (x : ℝ) := if right then (1+x)/2 else x/2

theorem split_lower (n : ℕ) (f : ℕ → ℤ) (right : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    atRow n x (subdivide n f right) ≤ atRow n (half right x) f := by
  cases right
  · exact split_left hx f n
  · exact split_right hx f n

theorem split_table (n : ℕ) (a : Table) (vertical right : Bool) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    surface (n+2) (n+1) x y (Core.split n a vertical right) ≤
      surface (n+2) (n+1) (if vertical then x else half right x)
        (if vertical then half right y else y) a := by
  cases vertical
  · unfold surface atRow
    rw [axes_commute x y (fun i j => (Core.split n a false right i j:ℝ)),
      axes_commute _ _ (fun i j => (a i j:ℝ))]
    exact value_mono hy _ _ fun j _ _ => split_lower (n+2) (fun i => a i j) right hx
  · exact value_mono hx _ _ fun i _ _ => split_lower (n+1) (a i) right hy

theorem half_cover {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ∃ (right : Bool) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 ∧ half right t = z := by
  have h0 := hz.1
  have h1 := hz.2
  rcases le_or_gt z (1/2) with h|h
  · exact ⟨false,2*z,⟨by linarith,by linarith⟩,by simp [half]⟩
  · exact ⟨true,2*z-1,⟨by linarith,by linarith⟩,by simp [half]⟩

theorem midpoint_coordinate (r t : ℕ) (h : (r+t)%2 = 0) (right : Bool) (z : ℝ) :
    pos (if right then (r+t)/2 else r) (if right then t else (r+t)/2) z =
      pos r t (half right z) := by
  have e : (((r+t)/2:ℕ):ℝ) = ((r:ℝ)+t)/2 := by
    rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by norm_num),Nat.cast_add,Nat.cast_ofNat]
  cases right <;> simp [pos,half,e] <;> ring

end Stage8Universal.Bernstein
