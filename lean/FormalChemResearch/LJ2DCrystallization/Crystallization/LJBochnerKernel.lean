module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Topology
open MeasureTheory Filter

noncomputable section

namespace LJBochnerKernel

abbrev Point2 := EuclideanSpace ℝ (Fin 2)

def CollisionFree {N : ℕ} (X : Fin N → Point2) : Prop :=
  ∀ i j : Fin N, i ≠ j → X i ≠ X j

def ljPotential (r : ℝ) : ℝ := r⁻¹ ^ 12 - 2 * r⁻¹ ^ 6

def ljPotentialM (m : ℕ) (r : ℝ) : ℝ := r⁻¹ ^ (2 * m) - 2 * r⁻¹ ^ m

def unorderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p => p.1 < p.2)

def ljEnergy {N : ℕ} (X : Fin N → Point2) : ℝ :=
  ∑ p ∈ unorderedPairs N, ljPotential ‖X p.1 - X p.2‖

theorem ljPotential_ge_neg_one (r : ℝ) : -1 ≤ ljPotential r := by
  unfold ljPotential
  nlinarith [sq_nonneg (r⁻¹ ^ 6 - 1)]

theorem ljPotential_eq_ljPotentialM_six (r : ℝ) : ljPotential r = ljPotentialM 6 r := rfl

theorem ljEnergy_eq_half_offDiag_sum {N : ℕ} (X : Fin N → Point2) :
    ljEnergy X = (1 / 2 : ℝ) * ∑ i, ∑ j with j ≠ i, ljPotential ‖X i - X j‖ := by
  let V (i j : Fin N) := ljPotential ‖X i - X j‖
  have hsym (i j : Fin N) : V i j = V j i := by simp only [V, norm_sub_rev (X i)]
  have hsplit (i j : Fin N) :
      (if i < j then V i j else 0) + (if j < i then V j i else 0) =
        (if j ≠ i then V i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne']
    · simp
    · simp [h, h.not_gt, h.ne, hsym j i]
  have hswap : (∑ i, ∑ j, if j < i then V j i else 0) =
      (∑ i, ∑ j, if i < j then V i j else 0) := Finset.sum_comm
  have hsum := congrArg (fun F : Fin N → Fin N → ℝ => ∑ i, ∑ j, F i j)
    (funext fun i => funext fun j => hsplit i j)
  simp only [Finset.sum_add_distrib, hswap] at hsum
  change (∑ p ∈ unorderedPairs N, V p.1 p.2) = _ * ∑ i, ∑ j with j ≠ i, V i j
  simp only [unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type]
  linarith

theorem ljEnergy_translation_invariant {N : ℕ} (X : Fin N → Point2) (v : Point2) :
    ljEnergy (fun i => X i + v) = ljEnergy X := by simp [ljEnergy]

theorem ljEnergy_isometry_invariant {N : ℕ} (X : Fin N → Point2)
    (T : Point2 → Point2) (hT : Isometry T) : ljEnergy (T ∘ X) = ljEnergy X := by
  simp only [ljEnergy, Function.comp_apply, ← dist_eq_norm, hT.dist_eq]

theorem cos_double_sum_eq_squares {N : ℕ} (X : Fin N → Point2) (ξ : Point2) :
    (∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ)) =
      (∑ i, Real.cos (2 * Real.pi * inner ℝ (X i) ξ)) ^ 2 +
      (∑ i, Real.sin (2 * Real.pi * inner ℝ (X i) ξ)) ^ 2 := by
  simp only [inner_sub_left, mul_sub, Real.cos_sub, Finset.sum_add_distrib, sq,
    ← Finset.mul_sum, ← Finset.sum_mul]

theorem cos_double_sum_nonneg {N : ℕ} (X : Fin N → Point2) (ξ : Point2) :
    0 ≤ ∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ) := by
  rw [cos_double_sum_eq_squares]
  positivity

theorem structure_factor_norm_sq_eq {N : ℕ} (X : Fin N → Point2) (ξ : Point2) :
    (∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ)) =
      ‖∑ i, Complex.exp (-(2 * Real.pi * Complex.I * (inner ℝ (X i) ξ : ℂ)))‖ ^ 2 := by
  have hphase (t : ℝ) : -(2 * Real.pi * Complex.I * (t : ℂ)) =
      ((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [cos_double_sum_eq_squares, Complex.sq_norm, Complex.normSq_apply]
  simp only [hphase,
    Complex.re_sum, Complex.im_sum, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, Finset.sum_neg_distrib, neg_mul_neg, sq]

theorem bochner_double_sum_eq_integral {N : ℕ} (X : Fin N → Point2)
    (f fhat : Point2 → ℝ) (hint : Integrable fhat)
    (hinv : ∀ x, f x = ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ x ξ)) :
    (∑ i, ∑ j, f (X i - X j)) =
      ∫ ξ, fhat ξ * ∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ) := by
  let K (i j : Fin N) (ξ : Point2) := fhat ξ * Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ)
  have hK (i j : Fin N) : Integrable (K i j) := by
    apply hint.mul_bdd (c := 1)
    · exact (show Continuous (fun ξ : Point2 => Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ))
        by fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => Real.abs_cos_le_one _
  simp only [Finset.mul_sum]
  change _ = ∫ ξ, ∑ i, ∑ j, K i j ξ
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hK i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hK _ j)]
  simp only [hinv, K]

theorem bochner_double_sum_nonneg {N : ℕ} (X : Fin N → Point2)
    (f fhat : Point2 → ℝ) (hint : Integrable fhat) (hpos : ∀ ξ, 0 ≤ fhat ξ)
    (hinv : ∀ x, f x = ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ x ξ)) :
    0 ≤ ∑ i, ∑ j, f (X i - X j) := by
  rw [bochner_double_sum_eq_integral X f fhat hint hinv]
  exact integral_nonneg fun ξ => mul_nonneg (hpos ξ) (cos_double_sum_nonneg X ξ)

theorem split_diagonal {N : ℕ} (Y : Fin N → Point2) (g : Point2 → ℝ) :
    (∑ i, ∑ j, g (Y i - Y j)) =
      (∑ i, ∑ j with j ≠ i, g (Y i - Y j)) + N * g 0 := by
  have hrow (i : Fin N) : (∑ j, g (Y i - Y j)) =
      (∑ j with j ≠ i, g (Y i - Y j)) + g 0 := by
    simp [Finset.filter_ne']
  simp [hrow, Finset.sum_add_distrib]

theorem lower_bound_of_pair_comparison {N : ℕ} (hN : 0 < N)
    (X Y : Fin N → Point2) (g : Point2 → ℝ)
    (hsum : 0 ≤ ∑ i, ∑ j, g (Y i - Y j))
    (hpair : ∀ i j, j ≠ i → g (Y i - Y j) ≤ ljPotential ‖X i - X j‖) :
    -(1 / 2 : ℝ) * g 0 ≤ ljEnergy X / N := by
  have hle : (∑ i, ∑ j with j ≠ i, g (Y i - Y j)) ≤
      ∑ i, ∑ j with j ≠ i, ljPotential ‖X i - X j‖ :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_filter.mp hj).2
  rw [split_diagonal] at hsum
  rw [le_div_iff₀ (by exact_mod_cast hN), ljEnergy_eq_half_offDiag_sum]
  linarith

theorem bochner_lj_lower_bound {N : ℕ} (hN : 0 < N) (X : Fin N → Point2)
    (hX : CollisionFree X) (f fhat : Point2 → ℝ) (hint : Integrable fhat)
    (hpos : ∀ ξ, 0 ≤ fhat ξ)
    (hinv : ∀ x, f x = ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ x ξ))
    (hminor : ∀ x, x ≠ 0 → f x ≤ ljPotential ‖x‖) :
    -(1 / 2 : ℝ) * f 0 ≤ ljEnergy X / N := by
  apply lower_bound_of_pair_comparison hN X X f (bochner_double_sum_nonneg X f fhat hint hpos hinv)
  exact fun i j hij => hminor _ (sub_ne_zero.mpr (hX i j hij.symm))

theorem bochner_lj_lower_bound_rescaled {N : ℕ} (hN : 0 < N) (X : Fin N → Point2)
    (hX : CollisionFree X) (ℓ : ℝ) (hℓ : 0 < ℓ) (g ghat : Point2 → ℝ)
    (hint : Integrable ghat) (hpos : ∀ ξ, 0 ≤ ghat ξ)
    (hinv : ∀ u, g u = ∫ ξ, ghat ξ * Real.cos (2 * Real.pi * inner ℝ u ξ))
    (hminor : ∀ u, u ≠ 0 → g u ≤ ljPotential (ℓ * ‖u‖)) :
    -(1 / 2 : ℝ) * g 0 ≤ ljEnergy X / N := by
  let Y (i : Fin N) := ℓ⁻¹ • X i
  apply lower_bound_of_pair_comparison hN X Y g (bochner_double_sum_nonneg Y g ghat hint hpos hinv)
  intro i j hij
  change g (ℓ⁻¹ • X i - ℓ⁻¹ • X j) ≤ _
  rw [← smul_sub]
  have hdiff := sub_ne_zero.mpr (hX i j hij.symm)
  have h := hminor _ (smul_ne_zero (inv_ne_zero hℓ.ne') hdiff)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ),
    ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] using h

/-- The excess splits exactly, even before imposing positivity or the pairwise minorant. -/
theorem bochner_lj_excess_identity {N : ℕ} (hN : 0 < N) (X : Fin N → Point2)
    (f fhat : Point2 → ℝ) (hint : Integrable fhat)
    (hinv : ∀ x, f x = ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ x ξ)) :
    ljEnergy X / N - (-(1 / 2 : ℝ) * f 0) =
      (1 / (2 * N : ℝ)) * (∑ i, ∑ j with j ≠ i, (ljPotential ‖X i - X j‖ - f (X i - X j))) +
      (1 / (2 * N : ℝ)) *
        ∫ ξ, fhat ξ * ∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ) := by
  rw [← bochner_double_sum_eq_integral X f fhat hint hinv, split_diagonal, ljEnergy_eq_half_offDiag_sum]
  simp only [Finset.sum_sub_distrib]
  field_simp [show (N : ℝ) ≠ 0 by positivity]
  ring

theorem bochner_lj_excess_terms_nonneg {N : ℕ} (X : Fin N → Point2) (hX : CollisionFree X)
    (f fhat : Point2 → ℝ) (hpos : ∀ ξ, 0 ≤ fhat ξ)
    (hminor : ∀ x, x ≠ 0 → f x ≤ ljPotential ‖x‖) :
    0 ≤ (1 / (2 * N : ℝ)) * (∑ i, ∑ j with j ≠ i, (ljPotential ‖X i - X j‖ - f (X i - X j))) ∧
    0 ≤ (1 / (2 * N : ℝ)) *
      ∫ ξ, fhat ξ * ∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ) := by
  constructor
  · apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      sub_nonneg.mpr (hminor _ (sub_ne_zero.mpr (hX i j (Finset.mem_filter.mp hj).2.symm)))
  · exact mul_nonneg (by positivity)
      (integral_nonneg fun ξ => mul_nonneg (hpos ξ) (cos_double_sum_nonneg X ξ))

def a2QuadForm (m n : ℤ) : ℤ := m ^ 2 + m * n + n ^ 2

def mod36Residues : Finset ℤ := {0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31}

theorem a2QuadForm_nonneg (m n : ℤ) : 0 ≤ a2QuadForm m n := by
  unfold a2QuadForm
  nlinarith [sq_nonneg (m + n), sq_nonneg m, sq_nonneg n]

theorem a2QuadForm_eq_zero_iff (m n : ℤ) : a2QuadForm m n = 0 ↔ m = 0 ∧ n = 0 := by
  constructor
  · intro h
    unfold a2QuadForm at h
    have hsq : m ^ 2 + n ^ 2 ≤ 0 := by nlinarith [sq_nonneg (m + n)]
    constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]
  · rintro ⟨rfl, rfl⟩
    norm_num [a2QuadForm]

theorem quad_mod_rep (m n : ℤ) (k : ℕ) (hk : 0 < k)
    (P : ℤ → Prop) (htable : ∀ a b : Fin k, P (a2QuadForm (a.val : ℤ) b.val % k)) :
    P (a2QuadForm m n % k) := by
  have hk' : 0 < (k : ℤ) := by exact_mod_cast hk
  let rep (x : ℤ) : Fin k := ⟨(x % k).toNat, by
    have := Int.emod_lt_of_pos x hk'
    omega⟩
  have hrep (x : ℤ) : ((rep x).val : ℤ) ≡ x [ZMOD (k : ℤ)] := by
    simpa [rep, Int.toNat_of_nonneg (Int.emod_nonneg x hk'.ne')] using
      Int.mod_modEq x (k : ℤ)
  have hmod : a2QuadForm (rep m).val (rep n).val ≡ a2QuadForm m n [ZMOD (k : ℤ)] :=
    (((hrep m).pow 2).add ((hrep m).mul (hrep n))).add ((hrep n).pow 2)
  exact (show _ = _ from hmod) ▸ htable (rep m) (rep n)

theorem a2QuadForm_mod_36 (m n : ℤ) : a2QuadForm m n % 36 ∈ mod36Residues := by
  let q := a2QuadForm m n
  have h4 : q % 4 ∈ ({0, 1, 3} : Finset ℤ) :=
    quad_mod_rep m n 4 (by decide) (fun r => r ∈ ({0, 1, 3} : Finset ℤ)) (by decide)
  have h9 : q % 9 ∈ ({0, 1, 3, 4, 7} : Finset ℤ) :=
    quad_mod_rep m n 9 (by decide) (fun r => r ∈ ({0, 1, 3, 4, 7} : Finset ℤ)) (by decide)
  change q % 36 ∈ mod36Residues
  have h4' : (q % 36) % 4 ∈ ({0, 1, 3} : Finset ℤ) := by
    rwa [Int.emod_emod_of_dvd q (by decide : (4 : ℤ) ∣ 36)]
  have h9' : (q % 36) % 9 ∈ ({0, 1, 3, 4, 7} : Finset ℤ) := by
    rwa [Int.emod_emod_of_dvd q (by decide : (9 : ℤ) ∣ 36)]
  generalize h : q % 36 = r at h4' h9' ⊢
  have hr : 0 ≤ r := by omega
  have hr' : r < 36 := by omega
  revert h4' h9'
  interval_cases r <;> decide

def e_lat (Z6 Z12 a : ℝ) : ℝ := (1 / 2) * (Z12 * a⁻¹ ^ 12 - 2 * Z6 * a⁻¹ ^ 6)

def a_star (Z6 Z12 : ℝ) : ℝ := (Z12 / Z6) ^ ((1 : ℝ) / 6)

def e_tri (Z6 Z12 : ℝ) : ℝ := -(Z6 ^ 2) / (2 * Z12)

theorem lattice_excess (Z6 Z12 a : ℝ) (h12 : 0 < Z12) :
    e_lat Z6 Z12 a - e_tri Z6 Z12 = (Z12 * a⁻¹ ^ 6 - Z6) ^ 2 / (2 * Z12) := by
  unfold e_lat e_tri
  generalize a⁻¹ = t
  field_simp
  ring

theorem a2_optimal_scaling_energy (Z6 Z12 : ℝ) (h6 : 0 < Z6) (h12 : 0 < Z12) :
    (∀ a > 0, e_tri Z6 Z12 ≤ e_lat Z6 Z12 a) ∧
    e_lat Z6 Z12 (a_star Z6 Z12) = e_tri Z6 Z12 ∧
    ∀ a > 0, (e_lat Z6 Z12 a = e_tri Z6 Z12 ↔ a = a_star Z6 Z12) := by
  have hstar : 0 < a_star Z6 Z12 := Real.rpow_pos_of_pos (div_pos h12 h6) _
  have hpow : (a_star Z6 Z12) ^ 6 = Z12 / Z6 := by
    simpa [a_star, one_div] using
      (Real.rpow_inv_natCast_pow (div_pos h12 h6).le (by decide : 6 ≠ 0))
  have hbal : Z12 * (a_star Z6 Z12)⁻¹ ^ 6 = Z6 := by
    rw [inv_pow, hpow, inv_div]
    field_simp
  have heq (a : ℝ) : e_lat Z6 Z12 a = e_tri Z6 Z12 ↔ Z12 * a⁻¹ ^ 6 = Z6 := by
    rw [← sub_eq_zero, lattice_excess _ _ _ h12]
    simp [h12.ne', sub_eq_zero]
  refine ⟨fun a _ => sub_nonneg.mp ?_, (heq _).mpr hbal, ?_⟩
  · rw [lattice_excess _ _ _ h12]
    positivity
  · intro a ha
    constructor
    · intro h
      have hinv : a⁻¹ ^ 6 = (a_star Z6 Z12)⁻¹ ^ 6 :=
        mul_left_cancel₀ h12.ne' ((heq a).mp h |>.trans hbal.symm)
      exact inv_injective ((pow_left_inj₀ (inv_nonneg.mpr ha.le)
        (inv_nonneg.mpr hstar.le) (by decide : 6 ≠ 0)).mp hinv)
    · rintro rfl
      exact (heq _).mpr hbal

theorem a2_optimal_scaling_deriv_zero (Z6 Z12 : ℝ) (h6 : 0 < Z6) (h12 : 0 < Z12) :
    HasDerivAt (e_lat Z6 Z12) 0 (a_star Z6 Z12) := by
  have hstar : 0 < a_star Z6 Z12 := Real.rpow_pos_of_pos (div_pos h12 h6) _
  obtain ⟨hlower, hattain, _⟩ := a2_optimal_scaling_energy Z6 Z12 h6 h12
  have hmin : IsLocalMin (e_lat Z6 Z12) (a_star Z6 Z12) := by
    filter_upwards [lt_mem_nhds hstar] with a ha
    exact hattain.le.trans (hlower a ha)
  have hd : DifferentiableAt ℝ (e_lat Z6 Z12) (a_star Z6 Z12) := by
    unfold e_lat
    fun_prop (disch := exact hstar.ne')
  simpa only [hmin.deriv_eq_zero] using hd.hasDerivAt

/-- Infimal energy per particle at a fixed particle number. -/
def E_min (N : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ X : Fin N → Point2, CollisionFree X ∧ ljEnergy X / N = e}

theorem infimum_bounds {e : ℝ}
    (hlower : ∀ N ≥ 1, ∀ X : Fin N → Point2, CollisionFree X → e ≤ ljEnergy X / N)
    (N : ℕ) (hN : 1 ≤ N) :
    e ≤ E_min N ∧ ∀ X : Fin N → Point2, CollisionFree X → E_min N ≤ ljEnergy X / N := by
  let A := {v : ℝ | ∃ X : Fin N → Point2, CollisionFree X ∧ ljEnergy X / N = v}
  have hlb : e ∈ lowerBounds A := by
    rintro _ ⟨X, hX, rfl⟩
    exact hlower N hN X hX
  let Y (i : Fin N) : Point2 := WithLp.toLp 2 (fun _ : Fin 2 => (i.val : ℝ))
  have hY : CollisionFree Y := by
    intro i j hij heq
    have hcoord := congrArg (fun x : Point2 => x 0) heq
    exact hij (Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val from hcoord)))
  have hne : A.Nonempty := ⟨_, Y, hY, rfl⟩
  exact ⟨le_csInf hne hlb, fun X hX => csInf_le (s := A) ⟨e, hlb⟩ ⟨X, hX, rfl⟩⟩

theorem thermodynamic_limit_of_universal_lower_bound (e : ℝ)
    (hlower : ∀ N ≥ 1, ∀ X : Fin N → Point2, CollisionFree X → e ≤ ljEnergy X / N)
    (N : ℕ → ℕ) (hN : ∀ k, 1 ≤ N k) (X : ∀ k, Fin (N k) → Point2)
    (hX : ∀ k, CollisionFree (X k))
    (hconv : Tendsto (fun k => ljEnergy (X k) / N k) atTop (𝓝 e)) :
    (∀ n ≥ 1, e ≤ E_min n) ∧ Tendsto (fun k => E_min (N k)) atTop (𝓝 e) := by
  refine ⟨fun n hn => (infimum_bounds hlower n hn).1, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    (fun k => (infimum_bounds hlower (N k) (hN k)).1)
    (fun k => (infimum_bounds hlower (N k) (hN k)).2 (X k) (hX k))

theorem thermodynamic_limit_of_vanishing_upper_error (e : ℝ)
    (hlower : ∀ N ≥ 1, ∀ X : Fin N → Point2, CollisionFree X → e ≤ ljEnergy X / N)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hupper : ∀ N ≥ 1, ∃ X : Fin N → Point2, CollisionFree X ∧ ljEnergy X / N ≤ e + ε N) :
    Tendsto E_min atTop (𝓝 e) := by
  have hconv : Tendsto (fun n => e + ε n) atTop (𝓝 e) := by
    simpa using (tendsto_const_nhds (x := e)).add hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (infimum_bounds hlower n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨X, hX, hle⟩ := hupper n hn
    exact ((infimum_bounds hlower n hn).2 X hX).trans hle

end LJBochnerKernel
