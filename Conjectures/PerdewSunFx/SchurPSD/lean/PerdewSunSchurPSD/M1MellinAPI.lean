import PerdewSunSchurPSD.M1AllDensityMaster

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
noncomputable section

namespace PerdewSunSchurPSD

def yukawaPhi (z : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (-s * z)

@[simp]
theorem yukawaPhi_zero : yukawaPhi 0 = 1 := by
  simp [yukawaPhi]

theorem yukawaPhi_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    yukawaPhi z = (1 - Real.exp (-z)) / z := by
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-x*z) / (-z))
      (Real.exp (-s*z)) s := by
    convert! (((hasDerivAt_id' s).neg.mul_const z).exp.div_const (-z)) using 1
    simp only [Pi.neg_apply]
    field_simp
  unfold yukawaPhi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous (fun s : ℝ => Real.exp (-s*z)) by fun_prop).intervalIntegrable _ _)]
  simp
  ring

theorem yukawaPhi_pos (z : ℝ) : 0 < yukawaPhi z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [yukawaPhi_of_ne_zero h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr h))) h
  · simp
  · rw [yukawaPhi_of_ne_zero h.ne']
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))) h

inductive ModMode where
  | base
  | cos (ω : ℝ)
  | gauss (β : ℝ) (positive : 0 < β)

def ModMode.eval (mode : ModMode) (t : ℝ) : ℝ :=
  match mode with
  | .base => 1
  | .cos ω => Real.cos (ω * Real.log t)
  | .gauss β _ => Real.exp (-β * (Real.log t)^2)

theorem modMode_inv (m : ModMode) (t : ℝ) : m.eval t⁻¹ = m.eval t := by
  cases m <;> simp [ModMode.eval, Real.log_inv]

theorem modMode_abs_le_one (m : ModMode) (t : ℝ) : |m.eval t| ≤ 1 := by
  cases m with
  | base => simp [ModMode.eval]
  | cos ω => exact Real.abs_cos_le_one _
  | gauss β h =>
    rw [ModMode.eval, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) (sq_nonneg _)

/-- The contact column is indexed by `none`, independently of the radial dictionary. -/
structure MellinBlock (ι : Type) where
  mode : ModMode
  rank : ℕ
  v0 : Fin rank → ℝ
  v : Fin rank → ι → ℝ

def MellinBlock.coeff {ι : Type} (B : MellinBlock ι) (l : Fin B.rank) : Option ι → ℝ
  | none => B.v0 l
  | some i => B.v l i

structure MellinCertSpec where
  nE : ℕ
  nY : ℕ
  p : Fin nE → ℝ
  a : Fin nY → ℝ
  p_pos : ∀ i, 0 < p i
  a_pos : ∀ i, 0 < a i
  nBE : ℕ
  nBY : ℕ
  E : Fin nBE → MellinBlock (Fin nE × Fin 3)
  Y : Fin nBY → MellinBlock (Fin nY)

def c0 (s : MellinCertSpec) : ℝ :=
  (∑ b, ∑ l, ((s.E b).v0 l)^2) + ∑ b, ∑ l, ((s.Y b).v0 l)^2

theorem c0_nonneg (s : MellinCertSpec) : 0 ≤ c0 s := by
  unfold c0
  positivity

/-- Coefficients of d! L_d^{1/2} for the orders attained by a pair of columns. -/
def hermiteLaguerre (d : ℕ) (z : ℝ) : ℝ :=
  match d with
  | 0 => 1
  | 1 => 3/2 - z
  | 2 => 15/4 - 5*z + z^2
  | 3 => 105/8 - 105/4*z + 21/2*z^2 - z^3
  | 4 => 945/16 - 315/2*z + 189/2*z^2 - 18*z^3 + z^4
  | _ => 0

def hermiteSingle (p : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  (p / Real.pi) ^ (3/2 : ℝ) * hermiteLaguerre m (p*r^2) * Real.exp (-(p*r^2))

def hermitePair (p q : ℝ) (m n : ℕ) (r : ℝ) : ℝ :=
  (q/(p+q))^m * (p/(p+q))^n * hermiteSingle (p*q/(p+q)) (m+n) r

def yukawaSingle (a r : ℝ) : ℝ :=
  a^2 / (4*Real.pi*r) * Real.exp (-a*r)

def yukawaPair (a b r : ℝ) : ℝ :=
  a^2*b^2 / (4*Real.pi*(a+b)) * Real.exp (-min a b*r) * yukawaPhi (|b-a| * r)

theorem yukawaPair_equal (a r : ℝ) (ha : 0 < a) :
    yukawaPair a a r = a^3 / (8*Real.pi) * Real.exp (-a*r) := by
  simp only [yukawaPair, sub_self, abs_zero, zero_mul, yukawaPhi_zero, mul_one, min_self]
  field_simp
  ring

def hermiteEntry {n : ℕ} (p : Fin n → ℝ) (a b r : ℝ) :
    Option (Fin n × Fin 3) → Option (Fin n × Fin 3) → ℝ
  | none, none => 0
  | some i, none => hermiteSingle (p i.1*a^2) i.2.val r
  | none, some j => hermiteSingle (p j.1*b^2) j.2.val r
  | some i, some j => hermitePair (p i.1*a^2) (p j.1*b^2) i.2.val j.2.val r

def yukawaEntry {n : ℕ} (y : Fin n → ℝ) (a b r : ℝ) :
    Option (Fin n) → Option (Fin n) → ℝ
  | none, none => 0
  | some i, none => yukawaSingle (y i*a) r
  | none, some j => yukawaSingle (y j*b) r
  | some i, some j => yukawaPair (y i*a) (y j*b) r

def mellinBlockKernel {ι : Type} [Fintype ι] (B : MellinBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℝ :=
  ∑ l, B.mode.eval (b/a) / (a*b) *
    ∑ i, ∑ j, B.coeff l i * B.coeff l j * K a b r i j

def mellinOffDiagKernel (s : MellinCertSpec) (a b r : ℝ) : ℝ :=
  (∑ i, mellinBlockKernel (s.E i) (hermiteEntry s.p) a b r) +
    ∑ i, mellinBlockKernel (s.Y i) (yukawaEntry s.a) a b r

def MellinReducedOK (s : MellinCertSpec) (α : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
    2*θ^3*(1/(2*u) + mellinOffDiagKernel s 1 θ u - α/2*(1+θ)) ≤ g u + θ^7*g (θ*u)

private theorem block_symm {ι : Type} [Fintype ι] (B : MellinBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ)
    (a b r : ℝ) (h : ∀ i j, K a b r i j = K b a r j i) :
    mellinBlockKernel B K a b r = mellinBlockKernel B K b a r := by
  unfold mellinBlockKernel
  rw [← modMode_inv B.mode (b/a), inv_div, mul_comm a b]
  refine Finset.sum_congr rfl fun l _ => congrArg (fun v : ℝ => B.mode.eval (a/b) / (b*a) * v) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [h, mul_comm (B.coeff l i)]

theorem mellinOffDiagKernel_symm (s : MellinCertSpec) (a b r : ℝ) :
    mellinOffDiagKernel s a b r = mellinOffDiagKernel s b a r := by
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => block_symm _ _ _ _ _ ?_)
    (Finset.sum_congr rfl fun i _ => block_symm _ _ _ _ _ ?_)
  · rintro (_|x) (_|y)
    · rfl
    · rfl
    · rfl
    simp only [hermiteEntry, hermitePair]
    rw [add_comm (s.p y.1*b^2), mul_comm (s.p y.1*b^2), add_comm y.2.val,
      mul_comm ((_ / _) ^ y.2.val)]
  · rintro (_|x) (_|y)
    · rfl
    · rfl
    · rfl
    simp only [yukawaEntry, yukawaPair]
    rw [mul_comm ((s.a y*b)^2), add_comm (s.a y*b), min_comm, abs_sub_comm]

private theorem block_scale {ι : Type} [Fintype ι] (B : MellinBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r t : ℝ) (ht : 0 < t)
    (h : ∀ i j, K (t*a) (t*b) (r/t) i j = t^3 * K a b r i j) :
    mellinBlockKernel B K (t*a) (t*b) (r/t) = t * mellinBlockKernel B K a b r := by
  unfold mellinBlockKernel
  rw [mul_div_mul_left _ _ ht.ne']
  simp only [Finset.mul_sum, h]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

private theorem hermiteSingle_scale (p : ℝ) (m : ℕ) (r t : ℝ) (ht : 0 < t) (hp : 0 ≤ p) :
    hermiteSingle (t^2*p) m (r/t) = t^3 * hermiteSingle p m r := by
  have pow : (t^2:ℝ) ^ (3/2:ℝ) = t^3 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    norm_num
  unfold hermiteSingle
  rw [show t^2*p*(r/t)^2 = p*r^2 by field_simp, mul_div_assoc,
    Real.mul_rpow (sq_nonneg t) (by positivity), pow]
  ring

private theorem hermitePair_scale (p q : ℝ) (m n : ℕ) (r t : ℝ) (ht : 0 < t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    hermitePair (t^2*p) (t^2*q) m n (r/t) = t^3 * hermitePair p q m n r := by
  have hn : t^2 ≠ 0 := by positivity
  unfold hermitePair
  rw [← mul_add, mul_div_mul_left _ _ hn, mul_div_mul_left _ _ hn,
    show t^2*p*(t^2*q) = t^2*(t^2*(p*q)) by ring, mul_div_mul_left _ _ hn,
    mul_div_assoc, hermiteSingle_scale _ _ _ _ ht (by positivity)]
  ring

theorem mellinOffDiagKernel_scale (s : MellinCertSpec) (a b r t : ℝ) (ht : 0 < t) :
    mellinOffDiagKernel s (t*a) (t*b) (r/t) = t * mellinOffDiagKernel s a b r := by
  unfold mellinOffDiagKernel
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => block_scale _ _ _ _ _ _ ht ?_)
    (Finset.sum_congr rfl fun i _ => block_scale _ _ _ _ _ _ ht ?_)
  · have e (p x : ℝ) : p*(t*x)^2 = t^2*(p*x^2) := by ring
    have hn (i : Fin s.nE) (x : ℝ) := mul_nonneg (s.p_pos i).le (sq_nonneg x)
    rintro (_|x) (_|y) <;> simp only [hermiteEntry, e, mul_zero]
    · exact hermiteSingle_scale _ _ _ _ ht (hn _ _)
    · exact hermiteSingle_scale _ _ _ _ ht (hn _ _)
    · exact hermitePair_scale _ _ _ _ _ _ ht (hn _ _) (hn _ _)
  · have e (p x : ℝ) : p*(t*x) = t*(p*x) := by ring
    have f (p : ℝ) : yukawaSingle (t*p) (r/t) = t^3 * yukawaSingle p r := by
      unfold yukawaSingle
      rw [show -(t*p)*(r/t) = -p*r by field_simp]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    rintro (_|x) (_|y) <;> simp only [yukawaEntry, e, f, mul_zero]
    simp only [yukawaPair, ← mul_add, ← mul_sub, ← mul_min_of_nonneg _ _ ht.le,
      abs_mul t, abs_of_pos ht, neg_mul]
    rw [show ∀ z : ℝ, t*z*(r/t) = z*r by intro z; field_simp]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp

end PerdewSunSchurPSD
