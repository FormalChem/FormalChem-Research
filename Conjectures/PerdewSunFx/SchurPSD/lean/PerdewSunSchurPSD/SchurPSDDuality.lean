import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ComplexConjugate
noncomputable section

namespace PerdewSunSchurPSD

abbrev Space := EuclideanSpace ℝ (Fin 3)

structure FiniteRankRDM (N : ℕ) where
  occ : Fin N → ℝ
  occ_bounds : ∀ i, 0 ≤ occ i ∧ occ i ≤ 1
  φ : Fin N → Space → ℂ
  overlap_integrable : ∀ i j, Integrable (fun x => conj (φ i x) * φ j x)
  orthonormal : ∀ i j, ∫ x, conj (φ i x) * φ j x = if i = j then 1 else 0

variable {N : ℕ}

/-- Compactly supported continuous orthonormal orbitals satisfy the analytic hypotheses. -/
def ofCompactOrbitals (occ : Fin N → ℝ) (ho : ∀ i, 0 ≤ occ i ∧ occ i ≤ 1)
    (φ : Fin N → Space → ℂ) (hc : ∀ i, Continuous (φ i)) (hs : ∀ i, HasCompactSupport (φ i))
    (hn : ∀ i j, ∫ x, conj (φ i x) * φ j x = if i = j then 1 else 0) : FiniteRankRDM N where
  occ := occ
  occ_bounds := ho
  φ := φ
  orthonormal := hn
  overlap_integrable i j := ((Complex.continuous_conj.comp (hc i)).mul (hc j)).integrable_of_hasCompactSupport
    ((hs j).mul_left)

variable (γ : FiniteRankRDM N)

def gamma (x y : Space) : ℂ := ∑ i, (γ.occ i : ℂ) * γ.φ i x * conj (γ.φ i y)
def density (x : Space) : ℝ := ∑ i, γ.occ i * ‖γ.φ i x‖ ^ 2
def exchangeHole (x y : Space) : ℝ := ‖gamma γ x y‖ ^ 2

theorem gamma_diag (x : Space) : gamma γ x x = (density γ x : ℂ) := by
  simp [gamma, density, mul_assoc, Complex.mul_conj']

theorem gamma_diag_re (x : Space) : (gamma γ x x).re = density γ x := by simp [gamma_diag]

theorem density_nonneg (x : Space) : 0 ≤ density γ x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (γ.occ_bounds i).1 (sq_nonneg _)

theorem exchangeHole_nonneg (x y : Space) : 0 ≤ exchangeHole γ x y := sq_nonneg _

theorem gamma_conj (x y : Space) : conj (gamma γ x y) = gamma γ y x := by
  simp [gamma, mul_comm, mul_assoc]

theorem exchangeHole_symm (x y : Space) : exchangeHole γ x y = exchangeHole γ y x := by
  rw [exchangeHole, exchangeHole, ← gamma_conj γ x y, Complex.norm_conj]

theorem exchangeHole_le_density_mul (x y : Space) :
    exchangeHole γ x y ≤ density γ x * density γ y := by
  let t (i : Fin N) := (γ.occ i : ℂ) * γ.φ i x * conj (γ.φ i y)
  have ht (i : Fin N) : ‖t i‖ = γ.occ i * ‖γ.φ i x‖ * ‖γ.φ i y‖ := by
    simp [t, Real.norm_eq_abs, abs_of_nonneg (γ.occ_bounds i).1]
  calc
    exchangeHole γ x y ≤ (∑ i, ‖t i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le Finset.univ t) 2
    _ ≤ density γ x * density γ y := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun i _ => mul_nonneg (γ.occ_bounds i).1 (sq_nonneg _)
      · exact fun i _ => mul_nonneg (γ.occ_bounds i).1 (sq_nonneg _)
      · intro i _
        rw [ht]
        exact le_of_eq (by ring)

private def feature (i j : Fin N) (x : Space) := γ.φ i x * conj (γ.φ j x)
private def mass (i j : Fin N) : ℂ := (γ.occ i : ℂ) * γ.occ j

private theorem conj_feature_integrable (i j : Fin N) :
    Integrable fun x => conj (feature γ i j x) := by simpa [feature] using γ.overlap_integrable i j

private theorem integral_conj_feature (i j : Fin N) :
    ∫ x, conj (feature γ i j x) = if i = j then 1 else 0 := by
  simpa [feature] using γ.orthonormal i j

private theorem exchangeHole_expansion (x y : Space) : (exchangeHole γ x y : ℂ) =
    ∑ i, ∑ j, mass γ i j * feature γ i j x * conj (feature γ i j y) := by
  rw [exchangeHole, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [gamma, map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    Finset.sum_mul, Finset.mul_sum, mass, feature]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp
  ring

theorem integral_exchangeHole_eq (x : Space) :
    ∫ y, exchangeHole γ x y = ∑ i, γ.occ i ^ 2 * ‖γ.φ i x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [exchangeHole_expansion]
  have h (i j : Fin N) := (conj_feature_integrable γ i j).const_mul (mass γ i j * feature γ i j x)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  simp_rw [integral_finsetSum _ (fun j _ => h _ j), integral_const_mul, integral_conj_feature]
  simp [mass, feature, Complex.mul_conj', sq]

theorem integral_exchangeHole_le_density (x : Space) : ∫ y, exchangeHole γ x y ≤ density γ x := by
  rw [integral_exchangeHole_eq]
  apply Finset.sum_le_sum
  intro i _
  have hi := mul_le_mul_of_nonneg_left (γ.occ_bounds i).2 (γ.occ_bounds i).1
  exact mul_le_mul_of_nonneg_right (by simpa [sq] using hi) (sq_nonneg _)

/-- Integrability of the finitely many orbital products against the test function. -/
def AdmissibleTest (g : Space → ℂ) : Prop :=
  ∀ i j, Integrable fun x => (γ.φ i x * conj (γ.φ j x)) * g x

theorem schur_psd_rank1_nonneg (g : Space → ℂ) (hg : AdmissibleTest γ g) :
    0 ≤ (∫ x, ∫ y, (exchangeHole γ x y : ℂ) * g x * conj (g y)).re := by
  let u (i j : Fin N) (x : Space) := feature γ i j x * g x
  have hu (i j : Fin N) : Integrable (u i j) := hg i j
  have hc (i j : Fin N) : Integrable fun y => conj (u i j y) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hu i j)
  have e (x y : Space) : (exchangeHole γ x y : ℂ) * g x * conj (g y) =
      ∑ i, ∑ j, (mass γ i j * u i j x) * conj (u i j y) := by
    rw [exchangeHole_expansion]
    simp only [Finset.sum_mul, u, map_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  have h₁ (x : Space) (i j : Fin N) := (hc i j).const_mul (mass γ i j * u i j x)
  have h₂ (i j : Fin N) := ((hu i j).const_mul (mass γ i j)).mul_const (conj (∫ x, u i j x))
  simp_rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h₁ _ i j),
    integral_finsetSum _ (fun j _ => h₁ _ _ j), integral_const_mul, integral_conj]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h₂ i j)]
  simp_rw [integral_finsetSum _ (fun j _ => h₂ _ j), integral_mul_const, integral_const_mul,
    mul_assoc, Complex.mul_conj', Complex.re_sum, mass]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg (γ.occ_bounds i).1 (γ.occ_bounds j).1) (sq_nonneg _)

abbrev PairSpace := Space × Space

def coulombHalf (x y : Space) : ℝ := 1 / (2 * ‖x - y‖)

def exchangeMagnitude (γ : FiniteRankRDM N) : ℝ :=
  ∫ x, ∫ y, coulombHalf x y * exchangeHole γ x y

theorem exchangeMagnitude_eq_half_coulomb :
    exchangeMagnitude γ = (1/2:ℝ) * ∫ x, ∫ y, exchangeHole γ x y / ‖x-y‖ := by
  unfold exchangeMagnitude
  have h (x y : Space) : coulombHalf x y * exchangeHole γ x y =
      (1/2:ℝ) * (exchangeHole γ x y / ‖x-y‖) := by
    simp only [coulombHalf, div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  simp_rw [h, integral_const_mul]

def dualSlack (lam : Space → ℝ) (F : Space → Space → ℝ) (x y : Space) : ℝ :=
  max 0 (coulombHalf x y + F x y - (lam x + lam y) / 2)

/-- Absolute integrability for the signed duality calculation and its Fubini step. -/
structure DualIntegrable (lam : Space → ℝ) (F : Space → Space → ℝ) : Prop where
  energy : Integrable fun z : PairSpace => coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2
  kernel : Integrable fun z : PairSpace => F z.1 z.2 * exchangeHole γ z.1 z.2
  weightedHole : Integrable fun z : PairSpace => lam z.1 * exchangeHole γ z.1 z.2
  densityCost : Integrable fun x => lam x * density γ x
  excess : Integrable fun z : PairSpace => density γ z.1 * density γ z.2 * dualSlack lam F z.1 z.2

theorem schur_psd_exchange_dual (lam : Space → ℝ) (hlam : ∀ x, 0 ≤ lam x)
    (F : Space → Space → ℝ) (hi : DualIntegrable γ lam F)
    (hF : 0 ≤ ∫ x, ∫ y, F x y * exchangeHole γ x y) :
    exchangeMagnitude γ ≤ (∫ x, lam x * density γ x) +
      ∫ x, ∫ y, density γ x * density γ y * dualSlack lam F x y := by
  let A (z : PairSpace) := coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2
  let B (z : PairSpace) := F z.1 z.2 * exchangeHole γ z.1 z.2
  let L (z : PairSpace) := lam z.1 * exchangeHole γ z.1 z.2
  let D (z : PairSpace) := density γ z.1 * density γ z.2 * dualSlack lam F z.1 z.2
  have hA : Integrable A := hi.energy
  have hB : Integrable B := hi.kernel
  have hL : Integrable L := hi.weightedHole
  have hD : Integrable D := hi.excess
  have hp (z : PairSpace) : A z + B z ≤ (1/2:ℝ) * (L z + L z.swap) + D z := by
    obtain ⟨x, y⟩ := z
    dsimp [A, B, L, D]
    rw [exchangeHole_symm γ y x]
    have he := mul_le_mul_of_nonneg_right (le_max_right 0
      (coulombHalf x y + F x y - (lam x + lam y)/2)) (exchangeHole_nonneg γ x y)
    have hd := mul_le_mul_of_nonneg_left (exchangeHole_le_density_mul γ x y)
      (le_max_left 0 (coulombHalf x y + F x y - (lam x + lam y)/2))
    dsimp [dualSlack]
    linarith only [he, hd]
  have h := integral_mono (hA.add hB)
    (((hL.add hL.swap).const_mul (1/2:ℝ)).add hD) hp
  change (∫ z, A z + B z) ≤ (∫ z, 1/2 * (L z + L z.swap) + D z) at h
  have hS : Integrable (fun z : PairSpace => L z.swap) := hL.swap
  have hLS : Integrable (fun z : PairSpace => L z + L z.swap) := hL.add hS
  have hs : (∫ z : PairSpace, L z.swap) = ∫ z, L z := integral_prod_swap L
  rw [integral_add hA hB, integral_add (hLS.const_mul (1/2:ℝ)) hD,
    integral_const_mul, integral_add hL hS, hs] at h
  have hm : ∫ z, L z ≤ ∫ x, lam x * density γ x := by
    rw [show (∫ z, L z) = ∫ x, ∫ y, L (x,y) from integral_prod L hL]
    change (∫ x, ∫ y, lam x * exchangeHole γ x y) ≤ _
    simp_rw [integral_const_mul]
    exact integral_mono_of_nonneg
      (.of_forall fun x => mul_nonneg (hlam x) (integral_nonneg (exchangeHole_nonneg γ x)))
      hi.densityCost (.of_forall fun x =>
        mul_le_mul_of_nonneg_left (integral_exchangeHole_le_density γ x) (hlam x))
  rw [← integral_prod B hB] at hF
  change (∫ x, ∫ y, A (x,y)) ≤ _ + (∫ x, ∫ y, D (x,y))
  rw [← integral_prod A hA, ← integral_prod D hD]
  change 0 ≤ ∫ z : PairSpace, B z at hF
  change (∫ z : PairSpace, A z) ≤ _ + ∫ z : PairSpace, D z
  linarith

theorem uniform_density_moment {ρ₀ : ℝ} (h₀ : 0 < ρ₀)
    (hu : ∀ x, density γ x = 0 ∨ density γ x = ρ₀) :
    ρ₀ ^ (1/3:ℝ) * (∫ x, density γ x) = ∫ x, density γ x ^ (4/3:ℝ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rcases hu x with h | h
  · rw [h, mul_zero, Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  · rw [h, show (4/3:ℝ) = 1/3 + 1 by norm_num, Real.rpow_add_one h₀.ne']

theorem schur_psd_integral_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (g : Ω → Space → ℂ)
    (hg : ∀ ω, AdmissibleTest γ (g ω))
    (hint : ∀ ω, Integrable fun z : PairSpace =>
      (exchangeHole γ z.1 z.2 : ℂ) * g ω z.1 * conj (g ω z.2))
    (hjoint : Integrable (fun q : Ω × PairSpace =>
      w q.1 * (g q.1 q.2.1 * conj (g q.1 q.2.2)).re * exchangeHole γ q.2.1 q.2.2)
      (μ.prod volume))
    (F : Space → Space → ℝ)
    (hF : ∀ x y, F x y = ∫ ω, w ω * (g ω x * conj (g ω y)).re ∂μ) :
    0 ≤ ∫ x, ∫ y, F x y * exchangeHole γ x y := by
  let K (ω : Ω) (z : PairSpace) := w ω * (g ω z.1 * conj (g ω z.2)).re * exchangeHole γ z.1 z.2
  have hj : Integrable (Function.uncurry K) (μ.prod volume) := hjoint
  have hpair (z : PairSpace) : F z.1 z.2 * exchangeHole γ z.1 z.2 = ∫ ω, K ω z ∂μ := by
    rw [hF, ← integral_mul_const]
  simp_rw [hpair (Prod.mk _ _)]
  rw [← integral_prod (fun z => ∫ ω, K ω z ∂μ) hj.integral_prod_right]
  change 0 ≤ ∫ z : PairSpace, ∫ ω, K ω z ∂μ
  rw [← integral_integral_swap hj]
  apply integral_nonneg
  intro ω
  let T (z : PairSpace) := (exchangeHole γ z.1 z.2 : ℂ) * g ω z.1 * conj (g ω z.2)
  have e (z : PairSpace) : K ω z = w ω * (T z).re := by
    simp [K, T, mul_assoc, mul_comm (exchangeHole γ _ _)]
  simp_rw [e, integral_const_mul]
  apply mul_nonneg (hw ω)
  have he : (∫ z, (T z).re) = (∫ z, T z).re := integral_re (hint ω)
  rw [he, show (∫ z, T z) = ∫ x, ∫ y, T (x,y) from integral_prod T (hint ω)]
  exact schur_psd_rank1_nonneg γ (g ω) (hg ω)

theorem density_integrable : Integrable (density γ) := by
  apply integrable_finsetSum
  intro i _
  have he (x : Space) : (conj (γ.φ i x) * γ.φ i x).re = ‖γ.φ i x‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact ((γ.overlap_integrable i i).re.congr (.of_forall he)).const_mul _

def radialPenalty (α : ℝ) (f : ℝ → ℝ) (r : ℝ) := max 0 (1/(2*r) + f r - α)
def radialCost (α : ℝ) (f : ℝ → ℝ) := α + 4*Real.pi *
  ∫ r in Set.Ioi (0:ℝ), r^2 * radialPenalty α f r

theorem radial_integral_three (f : ℝ → ℝ) :
    (∫ z : Space, f ‖z‖) = 4*Real.pi * ∫ r in Set.Ioi (0:ℝ), r^2 * f r := by
  rw [integral_fun_norm_addHaar volume f]
  simp [Space, Measure.real, ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  ring

def scaledKernel (s : ℝ) (f : ℝ → ℝ) (x y : Space) := s * f (s * ‖x-y‖)

private theorem scaled_slack (s α : ℝ) (hs : 0 < s) (f : ℝ → ℝ) (x y : Space) :
    dualSlack (fun _ => α*s) (scaledKernel s f) x y =
      s * radialPenalty α f ‖s • (x-y)‖ := by
  rw [dualSlack, radialPenalty, mul_max_of_nonneg _ _ hs.le, mul_zero]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, scaledKernel, coulombHalf]
  congr 1
  by_cases h : ‖x-y‖ = 0
  · simp [h]; ring
  · field_simp
    ring

theorem schur_psd_bounded_density_bound {ρmax α : ℝ} (hr : 0 < ρmax)
    (hρ : ∀ x, density γ x ≤ ρmax) (hα : 0 ≤ α) (f : ℝ → ℝ)
    (hrf : IntegrableOn (fun r : ℝ => r^2 * radialPenalty α f r) (Set.Ioi 0))
    (hi : DualIntegrable γ (fun _ => α * ρmax^(1/3:ℝ)) (scaledKernel (ρmax^(1/3:ℝ)) f))
    (hF : 0 ≤ ∫ x, ∫ y, scaledKernel (ρmax^(1/3:ℝ)) f x y * exchangeHole γ x y) :
    exchangeMagnitude γ ≤ radialCost α f * ρmax^(1/3:ℝ) * ∫ x, density γ x := by
  let s := ρmax ^ (1/3:ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hcube : s^3 = ρmax := by
    simpa [s, one_div] using Real.rpow_inv_natCast_pow hr.le (by decide : 3 ≠ 0)
  let G (z : Space) := radialPenalty α f ‖z‖
  have hG : Integrable G := (integrable_fun_norm_addHaar volume).2 (by simpa [Space] using hrf)
  let K (z : Space) := G (s • z)
  have hK : Integrable K := hG.comp_smul hs.ne'
  have hKn (z : Space) : 0 ≤ K z := le_max_left _ _
  have hscale : (∫ z, K z) = ρmax⁻¹ * (∫ z, G z) := by
    simpa [K, Space, hcube] using Measure.integral_comp_smul_of_nonneg volume G s (hR := hs.le)
  have hdual := schur_psd_exchange_dual γ (fun _ => α*s) (fun _ => mul_nonneg hα hs.le)
    (scaledKernel s f) hi hF
  have hsl (x y : Space) : dualSlack (fun _ : Space => α*s) (scaledKernel s f) x y = s*K (x-y) :=
    scaled_slack s α hs f x y
  simp_rw [hsl] at hdual
  let c := ρmax * s * ∫ z, K z
  have hinner (x : Space) : (∫ y, density γ x * density γ y * (s * K (x-y))) ≤ density γ x * c := by
    have he := integral_mono_of_nonneg (f := fun y => density γ x * density γ y * (s * K (x-y)))
      (g := fun y => (density γ x * ρmax * s) * K (x-y))
      (.of_forall fun y => mul_nonneg (mul_nonneg (density_nonneg γ x) (density_nonneg γ y)) (mul_nonneg hs.le (hKn _)))
      ((hK.comp_sub_left x).const_mul _)
      (.of_forall fun y => by
        dsimp
        rw [← mul_assoc]
        gcongr
        · exact hKn _
        · exact density_nonneg γ x
        · exact hρ y)
    rw [integral_const_mul, integral_sub_left_eq_self K volume x] at he
    dsimp [c]
    linarith only [he]
  have hout := integral_mono_of_nonneg
    (f := fun x => ∫ y, density γ x * density γ y * (s * K (x-y)))
    (.of_forall fun x => integral_nonneg fun y =>
      mul_nonneg (mul_nonneg (density_nonneg γ x) (density_nonneg γ y)) (mul_nonneg hs.le (hKn _)))
    ((density_integrable γ).mul_const c) (.of_forall hinner)
  rw [integral_mul_const] at hout
  rw [integral_const_mul] at hdual
  have hc : c = s * (4*Real.pi * ∫ r in Set.Ioi (0:ℝ), r^2 * radialPenalty α f r) := by
    dsimp [c]
    rw [hscale, show (∫ z, G z) = _ from radial_integral_three (radialPenalty α f)]
    field_simp
  rw [hc] at hout
  change exchangeMagnitude γ ≤ radialCost α f * s * _
  dsimp [radialCost]
  linarith only [hdual, hout]

theorem schur_psd_uniform_domain_bound {ρ₀ α : ℝ} (hr : 0 < ρ₀)
    (hu : ∀ x, density γ x = 0 ∨ density γ x = ρ₀) (hα : 0 ≤ α) (f : ℝ → ℝ)
    (hrf : IntegrableOn (fun r : ℝ => r^2 * radialPenalty α f r) (Set.Ioi 0))
    (hi : DualIntegrable γ (fun _ => α * ρ₀^(1/3:ℝ)) (scaledKernel (ρ₀^(1/3:ℝ)) f))
    (hF : 0 ≤ ∫ x, ∫ y, scaledKernel (ρ₀^(1/3:ℝ)) f x y * exchangeHole γ x y) :
    exchangeMagnitude γ ≤ radialCost α f * ∫ x, density γ x^(4/3:ℝ) := by
  rw [← uniform_density_moment γ hr hu, ← mul_assoc]
  exact schur_psd_bounded_density_bound γ hr (fun x => (hu x).elim
    (fun h => h.trans_le hr.le) (fun h => h.le)) hα f hrf hi hF

set_option maxHeartbeats 600000 in
theorem exchangeHole_integrable : Integrable (fun z : PairSpace => exchangeHole γ z.1 z.2) := by
  have hh : Integrable (fun z : PairSpace => (exchangeHole γ z.1 z.2 : ℂ)) := by
    simp_rw [exchangeHole_expansion]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    have hf : Integrable (feature γ i j) := by
      change Integrable (fun x : Space => γ.φ i x * conj (γ.φ j x))
      simpa [mul_comm] using γ.overlap_integrable j i
    exact (hf.const_mul (mass γ i j)).mul_prod (conj_feature_integrable γ i j)
  simpa using hh.re

def planeWave (ξ x : Space) := Complex.exp ((inner ℝ ξ x : ℝ) * Complex.I)

private theorem planeWave_norm (ξ x : Space) : ‖planeWave ξ x‖ = 1 := by simp [planeWave]

private theorem planeWave_product (ξ x y : Space) :
    (planeWave ξ x * conj (planeWave ξ y)).re = Real.cos (inner ℝ ξ (x-y)) := by
  rw [planeWave, planeWave, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg, ← sub_mul,
    ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_re]

/-- Every finite nonnegative spectral measure yields a positive pairing with the exchange hole. -/
theorem spectral_measure_exchange_nonneg (μ : Measure Space) [IsFiniteMeasure μ] :
    0 ≤ ∫ x, ∫ y, (∫ ξ, Real.cos (inner ℝ ξ (x-y)) ∂μ) * exchangeHole γ x y := by
  have hH := exchangeHole_integrable γ
  have hc (ξ : Space) : Continuous (planeWave ξ) := by unfold planeWave; fun_prop
  apply schur_psd_integral_nonneg γ μ (fun _ => 1) (fun _ => zero_le_one) planeWave
  · intro ξ i j
    have h : Integrable (fun x => γ.φ i x * conj (γ.φ j x)) := by
      simpa [mul_comm] using γ.overlap_integrable j i
    apply h.norm.mono' (h.aestronglyMeasurable.mul (hc ξ).aestronglyMeasurable)
    exact .of_forall fun x => by simp [planeWave_norm]
  · intro ξ
    have hM : AEStronglyMeasurable (fun z : PairSpace => (exchangeHole γ z.1 z.2 : ℂ)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hH.aestronglyMeasurable
    apply hH.mono' ((hM.mul ((hc ξ).comp continuous_fst).aestronglyMeasurable).mul
      ((Complex.continuous_conj.comp (hc ξ)).comp continuous_snd).aestronglyMeasurable)
    exact .of_forall fun z => by simp [planeWave_norm, abs_of_nonneg (exchangeHole_nonneg γ _ _)]
  · have hp : Continuous (fun q : Space × PairSpace => (planeWave q.1 q.2.1 * conj (planeWave q.1 q.2.2)).re) := by
      unfold planeWave
      fun_prop
    have hi : Integrable (fun q : Space × PairSpace => exchangeHole γ q.2.1 q.2.2) (μ.prod volume) :=
      hH.comp_snd μ
    simp only [one_mul]
    apply hi.mono' (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro q
    change ‖(planeWave q.1 q.2.1 * conj (planeWave q.1 q.2.2)).re * exchangeHole γ _ _‖ ≤ _
    rw [planeWave_product, Real.norm_eq_abs, abs_mul, abs_of_nonneg (exchangeHole_nonneg γ _ _)]
    exact mul_le_of_le_one_left (exchangeHole_nonneg γ _ _) (Real.abs_cos_le_one _)
  · intro x y
    simp only [one_mul, planeWave_product]

/-- One fully occupied normalized orbital on the unit ball. -/
theorem exists_occupied_rank_one :
    ∃ γ : FiniteRankRDM 1, γ.occ 0 = 1 ∧ 0 < density γ 0 := by
  classical
  let U := Metric.ball (0 : Space) 1
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hf : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have hp : 0 < volume.real U := ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero _
    ⟨0, Metric.mem_ball_self (by norm_num)⟩) hf
  let c := (Real.sqrt (volume.real U))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hn : volume.real U * (c*c) = 1 := by
    dsimp [c]
    have he := Real.sq_sqrt hp.le
    field_simp
    linarith
  let u := U.indicator (fun _ : Space => (c : ℂ))
  have he (x : Space) : conj (u x) * u x = U.indicator (fun _ : Space => ((c*c:ℝ) : ℂ)) x := by
    by_cases hx : x ∈ U <;> simp [u, hx]
  let γ : FiniteRankRDM 1 := {
    occ := fun _ => 1
    occ_bounds := fun _ => ⟨zero_le_one, le_rfl⟩
    φ := fun _ => u
    overlap_integrable := fun _ _ => by
      simp_rw [he]
      exact (integrableOn_const hf).integrable_indicator hu
    orthonormal := fun i j => by
      simp_rw [he]
      simp only [integral_indicator hu, setIntegral_const, Subsingleton.elim i j, ↓reduceIte]
      simpa [Complex.real_smul] using congrArg Complex.ofReal hn }
  refine ⟨γ, rfl, ?_⟩
  have h0 : (0:Space) ∈ U := Metric.mem_ball_self (by norm_num)
  simpa [γ, density, u, h0] using (sq_pos_of_pos hc)

theorem sinc_axis_average (z : ℝ) :
    (Real.sinc z : ℂ) = (1/2:ℂ) * ∫ t in (-1:ℝ)..1, Complex.exp ((z*t:ℝ) * Complex.I) := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num
  have h := intervalIntegral.integral_comp_mul_left (a:=(-1:ℝ)) (b:=1)
    (fun t : ℝ => Complex.exp (t*Complex.I)) hz
  simp only [mul_neg, mul_one] at h
  rw [h, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  push_cast
  field_simp [show (z:ℂ) ≠ 0 by exact_mod_cast hz]


theorem scaled_dual_integrable {ρmax α s : ℝ} (hs : 0 < s)
    (hρ : ∀ x, density γ x ≤ ρmax) (f : ℝ → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ r, |f r| ≤ M)
    (hrf : IntegrableOn (fun r : ℝ => r^2 * radialPenalty α f r) (Set.Ioi 0)) :
    DualIntegrable γ (fun _ => α*s) (scaledKernel s f) := by
  let H (z : PairSpace) := exchangeHole γ z.1 z.2
  let F (z : PairSpace) := scaledKernel s f z.1 z.2
  let D (z : PairSpace) := density γ z.1 * density γ z.2 *
    dualSlack (fun _ => α*s) (scaledKernel s f) z.1 z.2
  have hH : Integrable H := exchangeHole_integrable γ
  have hF : Continuous F := by dsimp [F, scaledKernel]; fun_prop
  have hFH : Integrable (fun z => F z*H z) := hH.bdd_mul hF.aestronglyMeasurable
    (.of_forall fun z => by
      change |s*f _| ≤ s*M
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (hM _) hs.le)
  let G (z : Space) := radialPenalty α f ‖z‖
  have hG : Integrable G := (integrable_fun_norm_addHaar volume).2 (by simpa [Space] using hrf)
  have hρi := density_integrable γ
  let K (z : Space) := G (s • z)
  have hK : Integrable K := hG.comp_smul hs.ne'
  have hKD : Integrable (fun z : PairSpace => density γ z.1 * K (z.2-z.1)) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hρi.mul_prod hK)
  have hD : Integrable D := by
    have hmeas (z : PairSpace) : D z = density γ z.2 * (s * (density γ z.1 * K (z.2-z.1))) := by
      dsimp [D,K,G]
      rw [scaled_slack s α hs, norm_smul, norm_smul, norm_sub_rev z.2 z.1]
      ring
    simp_rw [funext hmeas]
    exact (hKD.const_mul s).bdd_mul hρi.aestronglyMeasurable.comp_snd (.of_forall fun z =>
      by simpa only [Real.norm_eq_abs, abs_of_nonneg (density_nonneg γ _)] using hρ z.2)
  refine ⟨?_, hFH, hH.const_mul _, hρi.const_mul _, hD⟩
  have habs := ((hH.const_mul (α*s)).add hD).add hFH.norm
  apply habs.mono'
  · apply AEStronglyMeasurable.mul _ hH.aestronglyMeasurable
    exact (measurable_const.div (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    obtain ⟨x,y⟩ := z
    have hn := exchangeHole_nonneg γ x y
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0
      (coulombHalf x y + scaledKernel s f x y - (α*s+α*s)/2)) hn
    have h₂ := mul_le_mul_of_nonneg_left (exchangeHole_le_density_mul γ x y)
      (le_max_left 0 (coulombHalf x y + scaledKernel s f x y - (α*s+α*s)/2))
    have h₃ := neg_abs_le (scaledKernel s f x y * exchangeHole γ x y)
    have h₄ : 0 ≤ coulombHalf x y := by unfold coulombHalf; positivity
    change |coulombHalf x y * exchangeHole γ x y| ≤ α*s*exchangeHole γ x y +
      density γ x * density γ y * max 0 (coulombHalf x y + scaledKernel s f x y - (α*s+α*s)/2) +
      |scaledKernel s f x y * exchangeHole γ x y|
    rw [abs_of_nonneg (mul_nonneg h₄ hn)]
    linarith only [h₁,h₂,h₃]

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Cylinder := WithLp 2 (ℝ × Plane)

private theorem ball_slice_integral (R : ℝ) (hR : 0 < R) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x in Metric.ball (0:Cylinder) R, g x.fst =
      ∫ z in -R..R, Real.pi * (R^2-z^2) * g z := by
  classical
  let U := Metric.ball (0:Cylinder) R
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  let I (p : ℝ × Plane) := U.indicator (fun x : Cylinder => g x.fst) (WithLp.toLp 2 p)
  have hci : Continuous (fun x : Cylinder => g x.fst) := hg.comp (by fun_prop)
  have hi : Integrable I := (WithLp.volume_preserving_toLp ℝ Plane).integrable_comp_of_integrable
    ((hci.continuousOn.integrableOn_compact (isCompact_closedBall (0:Cylinder) R)).mono_set
      Metric.ball_subset_closedBall |>.integrable_indicator hu)
  have hsec (z : ℝ) (y : Plane) : I (z,y) =
      (Metric.ball (0:Plane) (Real.sqrt (R^2-z^2))).indicator (fun _ => g z) y := by
    have e : WithLp.toLp 2 (z,y) ∈ U ↔ y ∈ Metric.ball (0:Plane) (Real.sqrt (R^2-z^2)) := by
      simp only [U, Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
      have hp := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (z,y))
      change ‖WithLp.toLp 2 (z,y)‖^2 = ‖z‖^2 + ‖y‖^2 at hp
      rw [Real.norm_eq_abs, sq_abs] at hp
      rw [← sq_lt_sq₀ (norm_nonneg _) hR.le, hp]
      constructor <;> intro h <;> linarith
    by_cases hy : y ∈ Metric.ball (0:Plane) (Real.sqrt (R^2-z^2))
    · simp [I, e.mpr hy, hy]
    · simp [I, mt e.mp hy, hy]
  rw [← integral_indicator hu]
  rw [← (WithLp.volume_preserving_toLp ℝ Plane).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × Plane)).measurableEmbedding]
  change (∫ p, I p) = _
  rw [show (∫ p, I p) = ∫ z, ∫ y, I (z,y) from integral_prod I hi]
  simp_rw [hsec, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : z ∈ Set.Ioc (-R) R
  · obtain ⟨hz₁,hz₂⟩ := hz
    have hn : 0 ≤ R^2-z^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ R+z) (sub_nonneg.mpr hz₂)]
    simp [Set.indicator_of_mem (show z ∈ Set.Ioc (-R) R from ⟨hz₁,hz₂⟩), Measure.real,
      EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal, Real.sqrt_nonneg, Real.pi_pos.le,
      Real.sq_sqrt hn, mul_comm (R^2-z^2)]
  · have hn : R^2-z^2 ≤ 0 := by
      by_cases he : z ≤ -R
      · nlinarith [mul_nonneg (show 0 ≤ -z-R by linarith) (show 0 ≤ -z+R by linarith)]
      · have hrz : R < z := lt_of_not_ge fun h => hz ⟨lt_of_not_ge he,h⟩
        nlinarith [mul_nonneg (show 0 ≤ z-R by linarith) (show 0 ≤ z+R by linarith)]
    simp [Set.indicator_of_notMem hz, Real.sqrt_eq_zero_of_nonpos hn]

private def alignAxis (v : Space) : Space ≃ₗᵢ[ℝ] Cylinder := by
  have dimC : Module.finrank ℝ Cylinder = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
    simp [Plane]
  let e : Space ≃ₗᵢ[ℝ] Cylinder := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr dimC.symm)).trans
    (stdOrthonormalBasis ℝ Cylinder).repr.symm
  let b : Cylinder := WithLp.toLp 2 (‖v‖, (0:Plane))
  exact e.trans (Submodule.reflection (ℝ ∙ (e v-b))ᗮ)

private theorem alignAxis_apply (v : Space) :
    alignAxis v v = WithLp.toLp 2 (‖v‖, (0:Plane)) := by
  unfold alignAxis
  rw [LinearIsometryEquiv.trans_apply]
  apply Submodule.reflection_sub
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  simp

private theorem ball_projection (v : Space) (R : ℝ) (hR : 0 < R) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x in Metric.ball (0:Space) R, g (inner ℝ x v) =
      ∫ z in -R..R, Real.pi * (R^2-z^2) * g (z*‖v‖) := by
  let e := alignAxis v
  have he (x : Space) : inner ℝ x v = (e x).fst * ‖v‖ := by
    rw [← e.inner_map_map x v, show e v = _ from alignAxis_apply v]
    simp [WithLp.prod_inner_apply, mul_comm]
  simp_rw [he]
  have hU : e ⁻¹' Metric.ball (0:Cylinder) R = Metric.ball 0 R := by
    ext x
    simp [Metric.mem_ball]
  have h := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun p : Cylinder => g (p.fst*‖v‖)) (Metric.ball 0 R)
  rw [hU] at h
  exact h.trans (ball_slice_integral R hR _ (hg.comp (continuous_id.mul_const _)))

private theorem interval_primitive (g : ℝ → ℝ) (hg : Continuous g) (R : ℝ) :
    HasDerivAt (fun r => ∫ z in -r..r, g z) (g R + g (-R)) R := by
  let P (s : ℝ) := ∫ z in (0:ℝ)..s, g z
  have hP (s : ℝ) : HasDerivAt P (g s) s := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable ..) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have he (s : ℝ) : (∫ z in -s..s, g z) = P s - P (-s) := by
    dsimp [P]
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ:=volume) 0 (-s))
      (hg.intervalIntegrable (μ:=volume) (-s) s)]
  simp_rw [he]
  convert! (hP R).sub ((hP (-R)).comp R (hasDerivAt_id R).neg) using 1
  all_goals first | rfl | simp

private theorem ball_projection_deriv (v : Space) (R : ℝ) (hR : 0 < R) (g : ℝ → ℝ) (hg : Continuous g) :
    HasDerivAt (fun r => ∫ x in Metric.ball (0:Space) r, g (inner ℝ x v))
      (2*Real.pi*R*(∫ z in -R..R, g (z*‖v‖))) R := by
  let G (z : ℝ) := g (z*‖v‖)
  have hG : Continuous G := hg.comp (continuous_id.mul_const _)
  let H (z : ℝ) := z^2*G z
  have hH : Continuous H := (continuous_id.pow 2).mul hG
  have hp (r : ℝ) (hr : 0 < r) : (∫ x in Metric.ball (0:Space) r, g (inner ℝ x v)) =
      Real.pi * (r^2*(∫ z in -r..r, G z) - ∫ z in -r..r, H z) := by
    rw [ball_projection v r hr g hg]
    have h (z : ℝ) : Real.pi * (r^2-z^2) * g (z*‖v‖) = Real.pi*(r^2*G z - H z) := by dsimp [G,H]; ring
    simp_rw [h, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul hG).intervalIntegrable ..
    · exact hH.intervalIntegrable ..
  apply HasDerivAt.congr_of_eventuallyEq _ (Filter.eventually_of_mem (Ioi_mem_nhds hR) hp)
  convert! (((hasDerivAt_id R).pow 2).mul (interval_primitive G hG R) |>.sub
    (interval_primitive H hH R)).const_mul Real.pi using 1
  all_goals first | rfl | (change _ = Real.pi * ((2 * R ^ (2-1) * 1 * _) + R^2 * (G R + G (-R)) - (H R + H (-R))); dsimp [H,G]; ring)


abbrev UnitSphere := Metric.sphere (0:Space) 1

def sphereIntegral (g : Space → ℝ) (r : ℝ) : ℝ :=
  ∫ u : UnitSphere, g (r • (u:Space)) ∂(volume : Measure Space).toSphere

private theorem continuous_sphereIntegral (g : Space → ℝ) (hg : Continuous g) :
    Continuous (sphereIntegral g) := by
  have h : Continuous (Function.uncurry (fun (r:ℝ) (u:UnitSphere) => g (r • (u:Space)))) := by
    fun_prop
  change Continuous (fun r : ℝ => ∫ u : UnitSphere, g (r • (u:Space)) ∂(volume : Measure Space).toSphere)
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Space).toSphere) h (s := Set.univ) isCompact_univ

private theorem ball_polar (g : Space → ℝ) (hg : Continuous g) (R : ℝ) (hR : 0 < R) :
    ∫ x in Metric.ball (0:Space) R, g x = ∫ t in (0:ℝ)..R, t^2*sphereIntegral g t := by
  classical
  let σ := (volume : Measure Space).toSphere
  let τ := Measure.volumeIoiPow 2
  let A := ({(0:Space)}ᶜ : Set Space)
  let U := Metric.ball (0:Space) R
  have hA : MeasurableSet A := (measurableSet_singleton _).compl
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  let q := U.indicator g
  have hi : Integrable q := ((hg.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) R)).mono_set Metric.ball_subset_closedBall).integrable_indicator hu
  let e := homeomorphUnitSphereProd Space
  have he : MeasurePreserving e (volume.comap ((↑) : A → Space)) (σ.prod τ) := by
    simpa [σ, τ, Space] using (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hq : Integrable (fun x : A => q x) (volume.comap ((↑) : A → Space)) :=
    (integrableOn_iff_comap_subtypeVal hA).1 hi.integrableOn
  let f (p : UnitSphere × Set.Ioi (0:ℝ)) := q (p.2.val • (p.1:Space))
  have ef (p : UnitSphere × Set.Ioi (0:ℝ)) : f p = q ((e.symm p : A):Space) := rfl
  have hf : Integrable f (σ.prod τ) := (he.symm e.toMeasurableEquiv).integrable_comp_of_integrable hq
  have heq : ∫ x, q x = ∫ p, f p ∂σ.prod τ := by
    rw [show (∫ x, q x) = ∫ x : A, q x ∂volume.comap ((↑) : A → Space) by
      rw [integral_subtype_comap hA, show volume.restrict A = volume from restrict_compl_singleton 0]]
    exact ((he.symm e.toMeasurableEquiv).integral_comp e.symm.measurableEmbedding (fun x : A => q x)).symm
  have hs (r : Set.Ioi (0:ℝ)) : (∫ u : UnitSphere, f (u,r) ∂σ) =
      (Set.Iio R).indicator (sphereIntegral g) (r:ℝ) := by
    have hn (u : UnitSphere) : ‖(u:Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hm (u : UnitSphere) : (r:ℝ) • (u:Space) ∈ U ↔ (r:ℝ) < R := by
      simp [U, Metric.mem_ball, norm_smul, abs_of_pos (Set.mem_Ioi.mp r.2), hn]
    by_cases h : (r:ℝ) < R
    · simp [f, q, h, hm, sphereIntegral, σ]
    · simp [f, q, h, hm]
  rw [← integral_indicator hu, show (∫ x, U.indicator g x) = _ from heq,
      integral_prod_symm f hf]
  simp_rw [hs]
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  simp only [τ, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      Real.toNNReal (r^2) • (Set.Iio R).indicator (sphereIntegral g) r)]
    have eqn (r : ℝ) : Real.toNNReal (r^2) • (Set.Iio R).indicator (sphereIntegral g) r =
        (Set.Iio R).indicator (fun s => s^2*sphereIntegral g s) r := by
      by_cases h : r < R <;> simp [Set.indicator, h, NNReal.smul_def, Real.toNNReal_of_nonneg (sq_nonneg r)]
    simp_rw [eqn]
    rw [setIntegral_indicator measurableSet_Iio]
    rfl
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem ball_polar_deriv (g : Space → ℝ) (hg : Continuous g) {R : ℝ} (hr : 0 < R) :
    HasDerivAt (fun r => ∫ x in Metric.ball (0:Space) r, g x) (R^2*sphereIntegral g R) R := by
  have hc := (continuous_id.pow 2).mul (continuous_sphereIntegral g hg)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ:=volume) 0 R)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hr) (fun r h => ball_polar g hg r h))

private theorem cos_average (a : ℝ) :
    (∫ t in (-1:ℝ)..1, Real.cos (t*a)) = 2*Real.sinc a := by
  by_cases ha : a = 0
  · norm_num [ha]
  · rw [intervalIntegral.integral_comp_mul_right Real.cos ha, integral_cos,
      Real.sinc_of_ne_zero ha]
    simp
    ring

/-- The normalized surface measure on the unit two-sphere has the sinc transform. -/
theorem sinc_eq_sphere_avg (k : ℝ) (x y : Space) :
    Real.sinc (k * ‖x-y‖) = (1 / (4*Real.pi)) *
    ∫ u : UnitSphere, Real.cos (inner ℝ (k • (u:Space)) (x-y)) ∂(volume : Measure Space).toSphere := by
  let v := k • (x-y)
  have hg : Continuous (fun z : Space => Real.cos (inner ℝ z v)) := by fun_prop
  have h := (ball_projection_deriv v 1 one_pos Real.cos Real.continuous_cos).unique
    (ball_polar_deriv (fun z : Space => Real.cos (inner ℝ z v)) hg one_pos)
  simp only [one_pow, one_mul, mul_one, sphereIntegral, one_smul, cos_average] at h
  have hs : Real.sinc ‖v‖ = Real.sinc (k * ‖x-y‖) := by
    simp only [v, norm_smul, Real.norm_eq_abs]
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk]
    · rw [abs_of_neg hk, neg_mul, Real.sinc_neg]
  have e (u : UnitSphere) : inner ℝ (k • (u:Space)) (x-y) = inner ℝ (u:Space) v := by
    simp [v, real_inner_smul_left, real_inner_smul_right]
  simp_rw [e]
  rw [← h, hs]
  field_simp
  ring

/-- Fourier transform of surface measure, including its imaginary part. -/
theorem sinc_eq_sphere_avg_exp (k : ℝ) (x y : Space) :
    (Real.sinc (k * ‖x-y‖) : ℂ) = ((1 / (4*Real.pi) : ℝ) : ℂ) *
      ∫ u : UnitSphere, planeWave (k • (u:Space)) (x-y) ∂(volume : Measure Space).toSphere := by
  let σ := (volume : Measure Space).toSphere
  let T (u : UnitSphere) := planeWave (k • (u:Space)) (x-y)
  have hT : Integrable T σ := by
    have hc : Continuous T := by unfold T planeWave; fun_prop
    apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    exact .of_forall fun u => (planeWave_norm _ _).le
  have hre : (∫ u, (T u).re ∂σ) = (∫ u, T u ∂σ).re := integral_re hT
  have him : (∫ u, (T u).im ∂σ) = (∫ u, T u ∂σ).im := integral_im hT
  have hzero : (∫ u, (T u).im ∂σ) = 0 := by
    let v := k • (x-y)
    have hg : Continuous (fun z : Space => Real.sin (inner ℝ z v)) := by fun_prop
    have h := (ball_projection_deriv v 1 one_pos Real.sin Real.continuous_sin).unique
      (ball_polar_deriv (fun z : Space => Real.sin (inner ℝ z v)) hg one_pos)
    have hz : (∫ z in (-1:ℝ)..1, Real.sin (z*‖v‖)) = 0 := by
      by_cases hv : ‖v‖ = 0
      · simp [hv]
      · rw [intervalIntegral.integral_comp_mul_right Real.sin hv, integral_sin]
        simp
    simp only [one_pow, one_mul, hz, mul_zero, sphereIntegral, one_smul] at h
    simpa only [σ,T,planeWave,Complex.exp_ofReal_mul_I_im,v,real_inner_smul_left,
      real_inner_smul_right] using h.symm
  change _ = ((1 / (4*Real.pi) : ℝ):ℂ) * ∫ u, T u ∂σ
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, ← hre]
    simpa only [T,σ,planeWave,Complex.exp_ofReal_mul_I_re] using sinc_eq_sphere_avg k x y
  · simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, ← him, hzero, mul_zero,
      zero_mul, add_zero]

/-- Positive semidefiniteness of every finite real Gram matrix of the three-dimensional sinc. -/
theorem sinc_kernel_psd {m : ℕ} (k : ℝ) (p : Fin m → Space) (c : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Real.sinc (k*‖p i-p j‖) := by
  let σ := (volume : Measure Space).toSphere
  let K (i j : Fin m) (u : UnitSphere) := c i*c j * Real.cos (inner ℝ (k • (u:Space)) (p i-p j))
  have hi (i j : Fin m) : Integrable (K i j) σ := by
    have hc : Continuous (K i j) := by dsimp [K]; fun_prop
    apply (integrable_const |c i*c j|).mono' hc.aestronglyMeasurable
    exact .of_forall fun u => by
      dsimp [K]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hEach (i j : Fin m) : c i*c j*Real.sinc (k*‖p i-p j‖) =
      (1/(4*Real.pi))*(∫ u, K i j u ∂σ) := by
    rw [sinc_eq_sphere_avg]
    dsimp [K,σ]
    rw [integral_const_mul]
    ring
  simp_rw [hEach, ← Finset.mul_sum]
  apply mul_nonneg (by positivity)
  simp_rw [← integral_finsetSum Finset.univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hi i j)]
  apply integral_nonneg
  intro u
  let z (i : Fin m) : ℂ := (c i:ℂ)*planeWave (k • (u:Space)) (p i)
  have e (i j : Fin m) : K i j u = (z i * conj (z j)).re := by
    simp only [K, z, map_mul, Complex.conj_ofReal, ← planeWave_product]
    rw [show ((c i:ℂ)*planeWave _ (p i))*((c j:ℂ)*conj (planeWave _ (p j))) =
      ((c i*c j : ℝ):ℂ) * (planeWave (k • (u:Space)) (p i)*conj (planeWave (k • (u:Space)) (p j))) by push_cast; ring]
    simp
  simp_rw [e, ← Complex.re_sum]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← map_sum, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

private theorem sinc_exchange_nonneg (k : ℝ) :
    0 ≤ ∫ x, ∫ y, Real.sinc (k*‖x-y‖)*exchangeHole γ x y := by
  let σ := (volume : Measure Space).toSphere
  let ψ (u : UnitSphere) : Space := k • (u:Space)
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have eqn (x y : Space) : Real.sinc (k*‖x-y‖) =
      (1/(4*Real.pi)) * ∫ ξ, Real.cos (inner ℝ ξ (x-y)) ∂σ.map ψ := by
    rw [sinc_eq_sphere_avg, integral_map hψ.aemeasurable (by fun_prop)]
  have he := spectral_measure_exchange_nonneg γ (σ.map ψ)
  simp_rw [eqn, mul_assoc, integral_const_mul]
  exact mul_nonneg (by positivity) he

/-- Nonnegative finite atomic spectral superpositions, paired with the exchange hole. -/
theorem sinc_sum_psd (l : List (ℝ × ℝ)) (hw : ∀ p ∈ l, 0 ≤ p.2) :
    0 ≤ ∫ x, ∫ y, (l.map fun p => p.2*Real.sinc (p.1*‖x-y‖)).sum * exchangeHole γ x y := by
  let K (p : ℝ × ℝ) (z : PairSpace) := Real.sinc (p.1*‖z.1-z.2‖) * exchangeHole γ z.1 z.2
  have hi (p : ℝ × ℝ) : Integrable (K p) :=
    (exchangeHole_integrable γ).bdd_mul (show Continuous (fun z : PairSpace => Real.sinc (p.1*‖z.1-z.2‖)) by
      fun_prop).aestronglyMeasurable (.of_forall fun z => Real.abs_sinc_le_one _)
  let L (s : List (ℝ×ℝ)) (z : PairSpace) := (s.map fun p => p.2*Real.sinc (p.1*‖z.1-z.2‖)).sum * exchangeHole γ z.1 z.2
  have Lcons (p : ℝ×ℝ) (s : List (ℝ×ℝ)) (z : PairSpace) : L (p::s) z = p.2*K p z + L s z := by
    simp [L,K,add_mul,mul_assoc]
  have hL (s : List (ℝ×ℝ)) : Integrable (L s) := by
    induction s with
    | nil => simp [L]
    | cons p s ih =>
      simp_rw [funext (Lcons p s)]
      exact ((hi p).const_mul p.2).add ih
  rw [← integral_prod (L l) (hL l)]
  change 0 ≤ ∫ z : PairSpace, L l z
  induction l with
  | nil => simp [L]
  | cons p l ih =>
    simp_rw [Lcons]
    rw [integral_add ((hi p).const_mul _) (hL l), integral_const_mul]
    have h : 0 ≤ ∫ z : PairSpace, K p z := by
      rw [show (∫ z : PairSpace, K p z) = ∫ x, ∫ y, K p (x,y) from integral_prod _ (hi p)]
      exact sinc_exchange_nonneg γ p.1
    exact add_nonneg (mul_nonneg (hw p (by simp)) h) (ih fun q hq => hw q (by simp [hq]))

end PerdewSunSchurPSD
