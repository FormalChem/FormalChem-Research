import PerdewSunSchurPSD6.S6Phase
import PerdewSunSchurPSD6.S6Laguerre
import PerdewSunSchurPSD6.S6HankelPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace PerdewSunSchurPSD6

open Complex
open scoped BigOperators

/-- Complex Mellin modulation mode: either a pure Mellin phasor `t ↦ t^{iω}` or the Gaussian
log-envelope `t ↦ exp(-β (log t)²)`.  Unlike `PerdewSunSchurPSD.ModMode` the phasor is genuinely
complex; its real part `cos(ω log t)` is the real modulation of the frozen real certificate, while
the imaginary part `sin(ω log t)` couples the real and imaginary parts of the amplitude. -/
inductive CMode where
  | phasor (ω : ℝ) : CMode
  | gauss (β : ℝ) (hβ : 0 < β) : CMode

namespace CMode

/-- The complex Mellin factor attached to a mode, evaluated at the scale ratio `t = b/a`. -/
def factor : CMode → ℝ → ℂ
  | .phasor ω, t => phase ω t
  | .gauss β _, t => (Real.exp (-β * (Real.log t) ^ 2) : ℂ)

theorem measurable_factor (m : CMode) : Measurable m.factor := by
  cases m with
  | phasor ω =>
      unfold factor phase
      exact Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp (measurable_const.mul Real.measurable_log)).mul_const _)
  | gauss β _ =>
      unfold factor
      exact Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.pow_const 2)))

/-- The Mellin factor is reciprocal-conjugate: `star (factor (1/t)) = factor t`. -/
theorem star_factor_inv (m : CMode) {t : ℝ} (ht : 0 < t) :
    star (m.factor t⁻¹) = m.factor t := by
  cases m with
  | phasor ω =>
      simp only [factor]
      rw [phase_reciprocal ω ht]
      exact Complex.conj_conj (phase ω t)
  | gauss β _ =>
      simp only [factor, Complex.star_def, Complex.conj_ofReal]
      congr 2
      rw [Real.log_inv]
      ring

/-- Equivalent form of `star_factor_inv`: `factor (1/t) = star (factor t)`. -/
theorem factor_inv (m : CMode) {t : ℝ} (ht : 0 < t) : m.factor t⁻¹ = star (m.factor t) := by
  rw [← star_factor_inv m ht]
  exact (Complex.conj_conj (m.factor t⁻¹)).symm

/-- The Mellin factor has unit modulus for a phasor and modulus at most one in general. -/
theorem factor_norm_le_one (m : CMode) (t : ℝ) : ‖m.factor t‖ ≤ 1 := by
  cases m with
  | phasor ω => simp only [factor, phase_norm]; exact le_refl _
  | gauss β h =>
      simp only [factor, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) (sq_nonneg _)

end CMode

/-- Complex-amplitude Mellin block. -/
structure CBlock (ι : Type) where
  mode : CMode
  rank : ℕ
  v0 : Fin rank → ℂ
  v : Fin rank → ι → ℂ

/-- Complex coefficient map, contact column at `none`. -/
def CBlock.coeff {ι : Type} (B : CBlock ι) (l : Fin B.rank) : Option ι → ℂ
  | none => B.v0 l
  | some i => B.v l i

theorem star_ofReal (r : ℝ) : star ((r : ℂ)) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-- Hermitian Gram factor `H = V^* V`. -/
def H {ι : Type} (B : CBlock ι) [Fintype ι] (l : Fin B.rank) (i j : ι) : ℂ :=
  ∑ k : Fin B.rank, star (B.v k i) * B.v k j

theorem herm_gram {ι : Type} (B : CBlock ι) [Fintype ι] (l : Fin B.rank) (i j : ι) :
    star (H B l i j) = H B l j i := by
  unfold H
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_star]

/-- Exact factorization of the Hermitian quadratic form. -/
theorem gram_quadratic_eq {ι : Type} (B : CBlock ι) [Fintype ι] (l : Fin B.rank) (x : ι → ℂ) :
    (∑ i, ∑ j, star (x i) * H B l i j * x j)
      = ∑ k : Fin B.rank, star (∑ i, B.v k i * x i) * (∑ i, B.v k i * x i) := by
  unfold H
  calc (∑ i, ∑ j, star (x i) * (∑ k, star (B.v k i) * B.v k j) * x j)
      = ∑ i, ∑ j, ∑ k, star (x i) * (star (B.v k i) * B.v k j) * x j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ k, ∑ j, star (x i) * (star (B.v k i) * B.v k j) * x j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, star (x i) * (star (B.v k i) * B.v k j) * x j := Finset.sum_comm
    _ = ∑ k : Fin B.rank, star (∑ i, B.v k i * x i) * (∑ i, B.v k i * x i) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul]
        ring

theorem star_mul_self_re (z : ℂ) : 0 ≤ (star z * z).re := by
  have h : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h, Complex.ofReal_re]
  exact Complex.normSq_nonneg z

/-- The complex Hermitian Gram is positive semidefinite. -/
theorem psd_gram {ι : Type} (B : CBlock ι) [Fintype ι] (l : Fin B.rank) (x : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, star (x i) * H B l i j * x j).re := by
  rw [gram_quadratic_eq, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => star_mul_self_re _

/-- Hermitian complex block form with a real matrix kernel. -/
def cBlockForm {ι : Type} [Fintype ι] (B : CBlock ι) (l : Fin B.rank)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℂ :=
  ∑ i, ∑ j, star (B.coeff l i) * B.coeff l j * (K a b r i j : ℂ)

/-- Complex Mellin block kernel with the full complex Mellin factor `factor (b/a)`. -/
def cBlockKernel {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℂ :=
  ∑ l, B.mode.factor (b / a) * (((a * b : ℝ) : ℂ))⁻¹ * cBlockForm B l K a b r

/-- Transposition duality of the Hermitian form under a symmetric real kernel. -/
theorem cBlockForm_conj_swap {ι : Type} [Fintype ι] (B : CBlock ι) (l : Fin B.rank)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ)
    (hK : ∀ i j, K a b r i j = K b a r j i) :
    star (cBlockForm B l K b a r) = cBlockForm B l K a b r := by
  have hsym : ∀ i j, K b a r i j = K a b r j i := fun i j => (hK j i).symm
  unfold cBlockForm
  calc star (∑ i, ∑ j, star (B.coeff l i) * B.coeff l j * (K b a r i j : ℂ))
      = ∑ i, ∑ j, (K b a r i j : ℂ) * star (B.coeff l j) * B.coeff l i := by
        rw [star_sum]
        simp only [star_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul, star_mul, star_star, star_ofReal]
        ring
    _ = ∑ i, ∑ j, (K a b r j i : ℂ) * star (B.coeff l j) * B.coeff l i := by
        simp only [hsym]
    _ = ∑ j, ∑ i, (K a b r j i : ℂ) * star (B.coeff l j) * B.coeff l i := Finset.sum_comm
    _ = ∑ i, ∑ j, star (B.coeff l i) * B.coeff l j * (K a b r i j : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **Kernel reciprocity `a ↔ b`**: the swapped kernel is the conjugated kernel, from
`CMode.star_factor_inv` and Hermitian transposition of the block form. -/
theorem cBlock_symm {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hK : ∀ i j, K a b r i j = K b a r j i) :
    cBlockKernel B K a b r = star (cBlockKernel B K b a r) := by
  unfold cBlockKernel
  rw [star_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : star (B.mode.factor (a / b)) = B.mode.factor (b / a) := by
    have h := CMode.star_factor_inv B.mode (div_pos hb ha)
    rwa [inv_div] at h
  have hconv : star (B.mode.factor (a / b) * (((b * a : ℝ) : ℂ))⁻¹ * cBlockForm B l K b a r)
      = B.mode.factor (b / a) * (((a * b : ℝ) : ℂ))⁻¹ * cBlockForm B l K a b r := by
    have hinv : star (((b * a : ℝ) : ℂ)⁻¹) = ((a * b : ℝ) : ℂ)⁻¹ := by
      rw [show (((b * a : ℝ) : ℂ))⁻¹ = ((((b * a)⁻¹ : ℝ)) : ℂ) by push_cast; ring, star_ofReal]
      push_cast
      ring
    rw [star_mul, star_mul, hinv, h1, cBlockForm_conj_swap B l K a b r hK]
    ring
  exact hconv.symm

/-- Real part of the block kernel is reciprocity symmetric. -/
theorem cBlock_symm_re {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hK : ∀ i j, K a b r i j = K b a r j i) :
    (cBlockKernel B K a b r).re = (cBlockKernel B K b a r).re := by
  rw [cBlock_symm B K a b r ha hb hK]
  exact Complex.conj_re _

/-- Dilation covariance of the complex block kernel. -/
theorem cBlock_scale {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r t : ℝ) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b)
    (hK : ∀ i j, K (t * a) (t * b) (r / t) i j = t ^ 3 * K a b r i j) :
    cBlockKernel B K (t * a) (t * b) (r / t) = (t : ℂ) * cBlockKernel B K a b r := by
  unfold cBlockKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hdiv : t * b / (t * a) = b / a := by field_simp
  have hform : cBlockForm B l K (t * a) (t * b) (r / t) = (t : ℂ) ^ 3 * cBlockForm B l K a b r := by
    unfold cBlockForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hK i j]
    push_cast
    ring
  rw [hdiv, hform]
  have hprod : (((t * a) * (t * b) : ℝ) : ℂ)⁻¹ = ((t : ℂ) ^ 2 * ((a * b : ℝ) : ℂ))⁻¹ := by
    congr 1
    push_cast
    ring
  rw [hprod, mul_inv]
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

/-- Complex certificate spec: `nE` Hermite–Laguerre centres with widths `p`, `nY` Yukawa rates
`y`, and Hermite–Laguerre blocks indexed by `Fin nE × Fin 7` (single orders `0..6`, hence pair
orders `0..12`).  Positivity of widths and rates is part of the data. -/
structure ComplexCertSpec where
  nE : ℕ
  nY : ℕ
  p : Fin nE → ℝ
  y : Fin nY → ℝ
  p_pos : ∀ i, 0 < p i
  y_pos : ∀ i, 0 < y i
  nBE : ℕ
  nBY : ℕ
  E : Fin nBE → CBlock (Fin nE × Fin 7)
  Y : Fin nBY → CBlock (Fin nY)

/-- Hermite–Laguerre entry kernel of the complex certificate: single orders `0..6` couple through
`hermitePair6` (pair order `d + e ≤ 12`), and the contact column `none` couples through
`hermiteSingle6`. -/
def hermiteEntry6 {n : ℕ} (p : Fin n → ℝ) (a b r : ℝ) :
    Option (Fin n × Fin 7) → Option (Fin n × Fin 7) → ℝ
  | none, none => 0
  | some i, none => hermiteSingle6 (p i.1 * a ^ 2) i.2.val r
  | none, some j => hermiteSingle6 (p j.1 * b ^ 2) j.2.val r
  | some i, some j => hermitePair6 (p i.1 * a ^ 2) (p j.1 * b ^ 2) i.2.val j.2.val r

/-- Yukawa entry kernel of the complex certificate, including the confluent diagonal case. -/
def yukawaEntry6 {n : ℕ} (y : Fin n → ℝ) (a b r : ℝ) :
    Option (Fin n) → Option (Fin n) → ℝ
  | none, none => 0
  | some i, none => PerdewSunSchurPSD.yukawaSingle (y i * a) r
  | none, some j => PerdewSunSchurPSD.yukawaSingle (y j * b) r
  | some i, some j => PerdewSunSchurPSD.yukawaPair (y i * a) (y j * b) r

/-- **Complex block kernel** with the Mellin prefactor `m(b/a)/(ab)` and the Hermitian Gram pairing
`D(a)^* H D(b)`; only the real part enters the off-diagonal energy. -/
def cBlockReal {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℝ :=
  (cBlockKernel B K a b r).re

/-- **The real-valued complex off-diagonal kernel**: the Hermite–Laguerre blocks and the Yukawa
blocks, each pairing the contact column `v0` with the radial columns and the radial columns with
each other. -/
def complexOffDiagKernel (cs : ComplexCertSpec) (a b r : ℝ) : ℝ :=
  (∑ i, cBlockReal (cs.E i) (hermiteEntry6 cs.p) a b r) +
    ∑ i, cBlockReal (cs.Y i) (yukawaEntry6 cs.y) a b r

/-- Contact cost with complex amplitudes. -/
def c0C (s : ComplexCertSpec) : ℝ :=
  (∑ b, ∑ l, ‖(s.E b).v0 l‖ ^ 2) + ∑ b, ∑ l, ‖(s.Y b).v0 l‖ ^ 2

theorem c0C_nonneg (s : ComplexCertSpec) : 0 ≤ c0C s := by
  unfold c0C
  refine add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun l _ => pow_nonneg (norm_nonneg _) 2
  · exact Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun l _ => pow_nonneg (norm_nonneg _) 2

/-- The empty certificate. -/
def zeroComplexSpec : ComplexCertSpec where
  nE := 0
  nY := 0
  p := fun i => i.elim0
  y := fun i => i.elim0
  p_pos := fun i => i.elim0
  y_pos := fun i => i.elim0
  nBE := 0
  nBY := 0
  E := fun i => i.elim0
  Y := fun i => i.elim0

/-- A sum over `Fin 0` vanishes. -/
theorem sum_fin_zero {α : Type} [AddCommMonoid α] (f : Fin 0 → α) : ∑ i, f i = 0 :=
  Finset.sum_eq_zero fun i _ => i.elim0

theorem c0C_zero : c0C zeroComplexSpec = 0 := by
  have h1 : (∑ b : Fin zeroComplexSpec.nBE,
      ∑ l, ‖(zeroComplexSpec.E b).v0 l‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun b _ => Fin.elim0 b
  have h2 : (∑ b : Fin zeroComplexSpec.nBY,
      ∑ l, ‖(zeroComplexSpec.Y b).v0 l‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun b _ => Fin.elim0 b
  unfold c0C
  rw [h1, h2, add_zero]

theorem complexOffDiagKernel_zero (a b r : ℝ) :
    complexOffDiagKernel zeroComplexSpec a b r = 0 := by
  have h1 : (∑ i : Fin zeroComplexSpec.nBE,
      cBlockReal (zeroComplexSpec.E i) (hermiteEntry6 zeroComplexSpec.p) a b r) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have h2 : (∑ i : Fin zeroComplexSpec.nBY,
      cBlockReal (zeroComplexSpec.Y i) (yukawaEntry6 zeroComplexSpec.y) a b r) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  unfold complexOffDiagKernel
  rw [h1, h2, add_zero]

/-- Pair kernels are symmetric under swapping both widths and both orders. -/
theorem hermitePair6_swap (p q : ℝ) (m n : ℕ) (r : ℝ) :
    hermitePair6 p q m n r = hermitePair6 q p n m r := by
  unfold hermitePair6
  rw [add_comm q p, Nat.add_comm m n, mul_comm q p]
  ring

/-- The Yukawa pair kernel is symmetric in its two rates. -/
theorem yukawaPair_swap (a b r : ℝ) :
    PerdewSunSchurPSD.yukawaPair a b r = PerdewSunSchurPSD.yukawaPair b a r := by
  unfold PerdewSunSchurPSD.yukawaPair
  rw [min_comm, abs_sub_comm]
  ring

/-- Entry kernels are `a ↔ b` symmetric under transposition of the index pair. -/
theorem hermiteEntry6_swap {n : ℕ} (p : Fin n → ℝ) (a b r : ℝ)
    (i j : Option (Fin n × Fin 7)) :
    hermiteEntry6 p a b r i j = hermiteEntry6 p b a r j i := by
  rcases i with (_ | ⟨i, d⟩) <;> rcases j with (_ | ⟨j, e⟩) <;>
    simp only [hermiteEntry6]
  · exact hermitePair6_swap _ _ d e r

theorem yukawaEntry6_swap {n : ℕ} (y : Fin n → ℝ) (a b r : ℝ)
    (i j : Option (Fin n)) :
    yukawaEntry6 y a b r i j = yukawaEntry6 y b a r j i := by
  rcases i with (_ | i) <;> rcases j with (_ | j) <;>
    simp only [yukawaEntry6]
  exact yukawaPair_swap _ _ _

/-- **Reciprocity symmetry** of the complex off-diagonal kernel. -/
theorem complexOffDiagKernel_symm (cs : ComplexCertSpec) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) :
    complexOffDiagKernel cs a b r = complexOffDiagKernel cs b a r := by
  have hE : ∀ i, cBlockReal (cs.E i) (hermiteEntry6 cs.p) a b r
      = cBlockReal (cs.E i) (hermiteEntry6 cs.p) b a r := fun i =>
    cBlock_symm_re (cs.E i) _ a b r ha hb (fun i j => hermiteEntry6_swap cs.p a b r i j)
  have hY : ∀ i, cBlockReal (cs.Y i) (yukawaEntry6 cs.y) a b r
      = cBlockReal (cs.Y i) (yukawaEntry6 cs.y) b a r := fun i =>
    cBlock_symm_re (cs.Y i) _ a b r ha hb (fun i j => yukawaEntry6_swap cs.y a b r i j)
  unfold complexOffDiagKernel
  rw [Finset.sum_congr rfl fun i _ => hE i, Finset.sum_congr rfl fun i _ => hY i]

/-- Dilation covariance of the single Hermite–Laguerre profile at a width scaled by `t²`. -/
theorem hermiteSingle6_scale (m : ℕ) {s r t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    hermiteSingle6 (t ^ 2 * s) m (r / t) = t ^ 3 * hermiteSingle6 s m r := by
  have hs' : (0 : ℝ) ≤ s / Real.pi := div_nonneg hs Real.pi_pos.le
  have e1 : t ^ 2 * s * (r / t) ^ 2 = s * r ^ 2 := by field_simp
  have e2 : t ^ 2 * s / Real.pi = t ^ 2 * (s / Real.pi) := by ring
  have e4 : (t ^ 2 : ℝ) ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [← Real.rpow_natCast t 2]
    rw [← Real.rpow_mul ht.le]
    rw [show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num]
    rw [Real.rpow_natCast]
  have e3 : (t ^ 2 * (s / Real.pi)) ^ (3 / 2 : ℝ) = t ^ 3 * (s / Real.pi) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hs', e4]
  unfold hermiteSingle6
  rw [e1, e2, e3]
  ring

/-- Dilation covariance of the pair Hermite–Laguerre profile. -/
theorem hermitePair6_scale (p q r t : ℝ) (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (m n : ℕ) :
    hermitePair6 (t ^ 2 * p) (t ^ 2 * q) m n (r / t) = t ^ 3 * hermitePair6 p q m n r := by
  unfold hermitePair6
  have htne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  have h1 : t ^ 2 * q / (t ^ 2 * p + t ^ 2 * q) = q / (p + q) := by
    rw [show t ^ 2 * p + t ^ 2 * q = t ^ 2 * (p + q) by ring, mul_div_mul_left _ _ htne]
  have h2 : t ^ 2 * p / (t ^ 2 * p + t ^ 2 * q) = p / (p + q) := by
    rw [show t ^ 2 * p + t ^ 2 * q = t ^ 2 * (p + q) by ring, mul_div_mul_left _ _ htne]
  have h3 : t ^ 2 * p * (t ^ 2 * q) / (t ^ 2 * p + t ^ 2 * q) = t ^ 2 * (p * q / (p + q)) := by
    rw [show t ^ 2 * p + t ^ 2 * q = t ^ 2 * (p + q) by ring,
      show t ^ 2 * p * (t ^ 2 * q) = t ^ 2 * (t ^ 2 * (p * q)) by ring]
    field_simp
  rw [h1, h2, h3]
  have hpqs : (0 : ℝ) ≤ p * q / (p + q) :=
    div_nonneg (mul_nonneg hp.le hq.le) (by positivity)
  rw [show hermiteSingle6 (t ^ 2 * (p * q / (p + q))) (m + n) (r / t)
      = t ^ 3 * hermiteSingle6 (p * q / (p + q)) (m + n) r from
    hermiteSingle6_scale (m + n) hpqs ht]
  ring

/-- Dilation covariance of the Hermite–Laguerre entries: the single and pair profiles scale as a
three-dimensional density. -/
theorem hermiteEntry6_scale {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) {a b r t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (i j : Option (Fin n × Fin 7)) :
    hermiteEntry6 p (t * a) (t * b) (r / t) i j = t ^ 3 * hermiteEntry6 p a b r i j := by
  rcases i with (_ | ⟨i, d⟩) <;> rcases j with (_ | ⟨j, e⟩) <;>
    simp only [hermiteEntry6, mul_zero]
  · rw [show p j * (t * b) ^ 2 = t ^ 2 * (p j * b ^ 2) by ring]
    exact hermiteSingle6_scale e (mul_nonneg (hp j).le (sq_nonneg b)) ht
  · rw [show p i * (t * a) ^ 2 = t ^ 2 * (p i * a ^ 2) by ring]
    exact hermiteSingle6_scale d (mul_nonneg (hp i).le (sq_nonneg a)) ht
  · rw [show p i * (t * a) ^ 2 = t ^ 2 * (p i * a ^ 2) by ring,
        show p j * (t * b) ^ 2 = t ^ 2 * (p j * b ^ 2) by ring]
    exact hermitePair6_scale (p i * a ^ 2) (p j * b ^ 2) r t
      (mul_pos (hp i) (pow_pos ha 2)) (mul_pos (hp j) (pow_pos hb 2)) ht d e

/-- Dilation covariance of the single Yukawa profile. -/
theorem yukawaSingle_scale {c r t : ℝ} (hc : 0 < c) (hr : 0 < r) (ht : 0 < t) :
    PerdewSunSchurPSD.yukawaSingle (t * c) (r / t) = t ^ 3 * PerdewSunSchurPSD.yukawaSingle c r := by
  have hexp : (-(t * c)) * (r / t) = -(c * r) := by field_simp
  rw [PerdewSunSchurPSD.yukawaSingle, PerdewSunSchurPSD.yukawaSingle, hexp]
  field_simp

/-- Dilation covariance of the Yukawa pair profile, including the confluent diagonal. -/
theorem yukawaPair_scale {c d r t : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t) :
    PerdewSunSchurPSD.yukawaPair (t * c) (t * d) (r / t) = t ^ 3 * PerdewSunSchurPSD.yukawaPair c d r := by
  have hmin : min (t * c) (t * d) = t * min c d := by
    rw [← mul_min_of_nonneg c d (le_of_lt ht)]
  have habs : |t * d - t * c| = t * |d - c| := by
    rw [← mul_sub, abs_mul, abs_of_pos ht]
  have hexp : (-(t * min c d)) * (r / t) = -(min c d * r) := by field_simp
  have hphi : t * |d - c| * (r / t) = |d - c| * r := by field_simp
  rw [PerdewSunSchurPSD.yukawaPair, PerdewSunSchurPSD.yukawaPair, hmin, habs, hexp, hphi]
  field_simp

/-- Dilation covariance of the Yukawa entries, including the confluent diagonal. -/
theorem yukawaEntry6_scale {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) {a b r t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (ht : 0 < t) (i j : Option (Fin n)) :
    yukawaEntry6 y (t * a) (t * b) (r / t) i j = t ^ 3 * yukawaEntry6 y a b r i j := by
  rcases i with (_ | i) <;> rcases j with (_ | j) <;> simp only [yukawaEntry6, mul_zero]
  · rw [show y j * (t * b) = t * (y j * b) by ring]
    exact yukawaSingle_scale (mul_pos (hy j) hb) hr ht
  · rw [show y i * (t * a) = t * (y i * a) by ring]
    exact yukawaSingle_scale (mul_pos (hy i) ha) hr ht
  · rw [show y i * (t * a) = t * (y i * a) by ring,
        show y j * (t * b) = t * (y j * b) by ring]
    exact yukawaPair_scale (mul_pos (hy i) ha) (mul_pos (hy j) hb) hr ht

/-- **Dilation covariance** of the complex off-diagonal kernel: `K(s a, s b, r/s) = s K(a,b,r)`. -/
theorem complexOffDiagKernel_scale (cs : ComplexCertSpec) {a b r s : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    complexOffDiagKernel cs (s * a) (s * b) (r / s) = s * complexOffDiagKernel cs a b r := by
  have hE : ∀ i, cBlockReal (cs.E i) (hermiteEntry6 cs.p) (s * a) (s * b) (r / s)
      = s * cBlockReal (cs.E i) (hermiteEntry6 cs.p) a b r := by
    intro i
    have h := congrArg Complex.re (cBlock_scale (cs.E i) (hermiteEntry6 cs.p) a b r s hs ha hb
      (fun i j => hermiteEntry6_scale cs.p cs.p_pos ha hb hs i j))
    unfold cBlockReal
    rw [h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hY : ∀ i, cBlockReal (cs.Y i) (yukawaEntry6 cs.y) (s * a) (s * b) (r / s)
      = s * cBlockReal (cs.Y i) (yukawaEntry6 cs.y) a b r := by
    intro i
    have h := congrArg Complex.re (cBlock_scale (cs.Y i) (yukawaEntry6 cs.y) a b r s hs ha hb
      (fun i j => yukawaEntry6_scale cs.y cs.y_pos ha hb hr hs i j))
    unfold cBlockReal
    rw [h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold complexOffDiagKernel
  rw [Finset.sum_congr rfl fun i _ => hE i, Finset.sum_congr rfl fun i _ => hY i,
    mul_add, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Real part of a single Hermitian Gram term. -/
theorem re_star_mul_mul_real (x y : ℂ) (k : ℝ) :
    (star x * y * (k : ℂ)).re = (x.re * y.re + x.im * y.im) * k := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Real-part splitting of the Hermitian pairing** into two real quadratic forms with the real
and imaginary parts of the complex amplitudes.  This reduces every complex certificate block to a
pair of real certificates. -/
theorem cBlockForm_re_split {ι : Type} [Fintype ι] (B : CBlock ι) (l : Fin B.rank)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) :
    (cBlockForm B l K a b r).re =
      ∑ i, ∑ j, ((B.coeff l i).re * (B.coeff l j).re + (B.coeff l i).im * (B.coeff l j).im)
        * K a b r i j := by
  unfold cBlockForm
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => re_star_mul_mul_real _ _ _

/-- Reduced residual `R(t,u) = 2 t³ (1/(2u) + K(1,t,u) - (α/2)(1+t))` on the frozen kernel. -/
def residual (s : PerdewSunSchurPSD.MellinCertSpec) (α t u : ℝ) : ℝ :=
  2 * t ^ 3 * (1 / (2 * u) + PerdewSunSchurPSD.mellinOffDiagKernel s 1 t u - α / 2 * (1 + t))

/-- **Complex residual** of the certificate: `2t³ (1/(2u) + K(1,t,u) - (α/2)(1+t)) - h u/u
- t⁶ h(tu)/u`, the quantity whose nonpositivity is certified region by region. -/
def complexResidual (cs : ComplexCertSpec) (α : ℝ) (h : ℝ → ℝ) (t u : ℝ) : ℝ :=
  2 * t ^ 3 * (1 / (2 * u) + complexOffDiagKernel cs 1 t u - α / 2 * (1 + t)) -
    h u / u - t ^ 6 * h (t * u) / u

/-- Degree-12 Laguerre expansion form of the residual. -/
def lagResidual (coef : ℕ → ℝ) (α t u : ℝ) : ℝ :=
  2 * t ^ 3 *
    (1 / (2 * u) + ∑ d ∈ Finset.range 13, coef d * (lag d).eval (t * u) - α / 2 * (1 + t))

theorem residual_eq (s : PerdewSunSchurPSD.MellinCertSpec) (α t u : ℝ) :
    residual s α t u = 2 * t ^ 3 *
      (1 / (2 * u) + PerdewSunSchurPSD.mellinOffDiagKernel s 1 t u - α / 2 * (1 + t)) := rfl

theorem lagResidual_eq (coef : ℕ → ℝ) (α t u : ℝ) :
    lagResidual coef α t u = 2 * t ^ 3 *
      (1 / (2 * u) + ∑ d ∈ Finset.range 13, coef d * (lag d).eval (t * u) - α / 2 * (1 + t)) := rfl

end PerdewSunSchurPSD6
