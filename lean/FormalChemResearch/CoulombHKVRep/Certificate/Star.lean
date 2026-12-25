module

public import FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.HohenbergKohn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Seven-mode fundamental-star and six-mode response certificates

The rational seven-plane-wave star model: exact diagonalization with multiplicities and
completeness, the gap, the Fourier density autocorrelation, the extrema of the synthesized
star density, the reduced-resolvent identity, the six-mode kinetic-scaled response with
eigenvalues `2/125` and `2/5`, and the sharp finite-model quantitative Hohenberg–Kohn
constant `2/125`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace FormalChemResearch.CoulombHKVRep.Certificate.Star

/-! ### Seven-mode star -/

/-- Integer momentum coordinates, in order `0,+x,-x,+y,-y,+z,-z`. -/
def starMode : Fin 7 → ℤ × ℤ × ℤ :=
  ![(0,0,0), (1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]

/-- The rational seven-mode truncated point-nucleus Hamiltonian. -/
def H_coul_7 : Matrix (Fin 7) (Fin 7) ℚ := fun i j =>
  if i = j then (if i = 0 then 0 else 1/2)
  else if i = 0 ∨ j = 0 then -1/2 else 0

/-- Rational representatives of the ground and excited radial eigenvectors. -/
def groundStar (i : Fin 7) : ℚ := if i = 0 then 3 else 1
def excitedStar (i : Fin 7) : ℚ := if i = 0 then -2 else 1

/-- The two radial eigenvectors and their squared norms. -/
theorem H_coul_7_radial :
    H_coul_7 *ᵥ groundStar = (-1 : ℚ) • groundStar ∧
    H_coul_7 *ᵥ excitedStar = (3/2 : ℚ) • excitedStar ∧
    groundStar ⬝ᵥ groundStar = 15 ∧ excitedStar ⬝ᵥ excitedStar = 10 := by
  decide +kernel

/-- Columns are ground, five independent zero-sum shell differences, excited. -/
def starBasis : Matrix (Fin 7) (Fin 7) ℚ := fun i j =>
  if j = 0 then groundStar i else if j = 6 then excitedStar i
  else if i = j then 1 else if i = 6 then -1 else 0

/-- The seven eigenvalues with multiplicities. -/
def starEnergy (j : Fin 7) : ℚ := if j = 0 then -1 else if j = 6 then 3/2 else 1/2

private def dualStarBasis : Matrix (Fin 7) (Fin 7) ℚ := fun i j =>
  if i = 0 then groundStar j / 15 else if i = 6 then excitedStar j / 10
  else (if i = j then 1 else 0) - (if j = 0 then 0 else 1/6)

/-- Exact diagonalization, including multiplicities and completeness. -/
theorem H_coul_7_diagonalization :
    H_coul_7 * starBasis = starBasis * Matrix.diagonal starEnergy ∧
    ∃ L : Matrix (Fin 7) (Fin 7) ℚ, L * starBasis = 1 ∧ starBasis * L = 1 := by
  exact ⟨by decide +kernel, dualStarBasis, by decide +kernel, by decide +kernel⟩

/-- The spectral gap is `3/2` above the ground energy `-1`. -/
theorem H_coul_7_gap :
    starEnergy 0 = -1 ∧ starEnergy 1 - starEnergy 0 = 3/2 ∧
    ∀ j : Fin 7, j ≠ 0 → 3/2 ≤ starEnergy j - starEnergy 0 := by decide +kernel

/-- Autocorrelation of the normalized orbital coefficients at a momentum transfer. -/
def densityFourier (k : ℤ × ℤ × ℤ) : ℚ :=
  (∑ i, ∑ j, if starMode i - starMode j = k then groundStar i * groundStar j else 0) / 15

/-- Exact Fourier density values of the star. -/
theorem densityFourier_star :
    densityFourier 0 = 1 ∧ (∀ i : Fin 6, densityFourier (starMode i.succ) = 2/5) ∧
    (∀ i : Fin 6, densityFourier (2 • starMode i.succ) = 1/15) ∧
    (∀ i j : Fin 6, i.val / 2 ≠ j.val / 2 →
      densityFourier (starMode i.succ + starMode j.succ) = 2/15) := by decide +kernel

/-- Square of the synthesized real orbital `(3+2 cos x+2 cos y+2 cos z)/√15`. -/
def starDensity (θ : Fin 3 → Real.Angle) : ℝ :=
  (3 + 2 * ∑ i, (θ i).cos)^2 / 15

/-- Extrema of the star density: range `[0, 27/5]`. -/
theorem starDensity_extrema :
    (∀ θ, 0 ≤ starDensity θ ∧ starDensity θ ≤ 27/5) ∧
    (∃ θ, starDensity θ = 0) ∧ (∃ θ, starDensity θ = 27/5) := by
  refine ⟨fun θ => ?_, ⟨![(Real.pi : Real.Angle), (Real.pi : Real.Angle),
    ((Real.pi/3 : ℝ) : Real.Angle)], ?_⟩, ⟨0, ?_⟩⟩
  · have bounds (i : Fin 3) : -1 ≤ (θ i).cos ∧ (θ i).cos ≤ 1 := by
      rw [← Real.Angle.coe_toReal (θ i), Real.Angle.cos_coe]
      exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have lo := (Finset.sum_le_sum (s := Finset.univ) fun i _ => (bounds i).1)
    have hi := (Finset.sum_le_sum (s := Finset.univ) fun i _ => (bounds i).2)
    norm_num at lo hi
    unfold starDensity
    constructor
    · positivity
    · nlinarith [mul_nonneg (show 0 ≤ 9 - (3 + 2 * ∑ i, (θ i).cos) by linarith)
          (show 0 ≤ 9 + (3 + 2 * ∑ i, (θ i).cos) by linarith)]
  · norm_num [starDensity, Fin.sum_univ_three, Real.Angle.cos_coe, Real.cos_pi_div_three]
  · norm_num [starDensity]

/-- Projected multiplication of the unnormalized ground orbital by `exp(i k·x)`. -/
def transitionStar : Matrix (Fin 7) (Fin 6) ℚ := fun i k =>
  ∑ j, if starMode i - starMode j = starMode k.succ then groundStar j else 0

/-- Rank-one ground-state projector. -/
def groundProjector : Matrix (Fin 7) (Fin 7) ℚ := fun i j => groundStar i * groundStar j / 15

/-- Reduced resolvent of the star Hamiltonian. -/
def reducedResolvent : Matrix (Fin 7) (Fin 7) ℚ := fun i j =>
  let s := excitedStar i * excitedStar j / 10
  (2/3) * ((if i = j then 1 else 0) - groundProjector i j - s) + (2/5) * s

/-- The reduced-resolvent identity. -/
theorem reducedResolvent_certificate :
    (H_coul_7 + 1) * reducedResolvent = 1 - groundProjector ∧
    reducedResolvent *ᵥ groundStar = 0 ∧ reducedResolvent.IsSymm := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Static spectral response `2 Bᵀ R B`, with the normalization `1/15`. -/
def minusChi : Matrix (Fin 6) (Fin 6) ℚ :=
  (2/15 : ℚ) • (transitionStar.transpose * reducedResolvent * transitionStar)

/-- Kinetic symmetrization on the six outer modes (`T = I/2`). -/
def S_coul_6 : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  (if i = j then 2/5 else 0) - 8/125

theorem S_coul_6_response : S_coul_6 = (1/2 : ℚ) • minusChi := by decide +kernel

theorem S_coul_6_symm : S_coul_6.IsSymm := by decide +kernel

/-- Real cast of the six-mode response matrix. -/
noncomputable def S_coul_6_real : Matrix (Fin 6) (Fin 6) ℝ :=
  S_coul_6.map (Rat.castHom ℝ)

/-- On this momentum shell both the left kinetic scaling and the symmetric
square-root scaling produce the same real response matrix. -/
theorem S_coul_6_kinetic_scaling :
    let T := (1/2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)
    let rootT := Real.sqrt (1/2) • (1 : Matrix (Fin 6) (Fin 6) ℝ)
    let C := minusChi.map (Rat.castHom ℝ)
    rootT * rootT = T ∧ T * C = S_coul_6_real ∧ rootT * C * rootT = S_coul_6_real := by
  have hs : Real.sqrt (1/2) * Real.sqrt (1/2) = (1/2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have hc : (1/2 : ℝ) • minusChi.map (Rat.castHom ℝ) = S_coul_6_real := by
    ext i j
    have h := congrFun (congrFun S_coul_6_response i) j
    change (1/2 : ℝ) * (minusChi i j : ℝ) = (S_coul_6 i j : ℝ)
    change S_coul_6 i j = (1/2 : ℚ) * minusChi i j at h
    rw [h]
    push_cast
    ring
  dsimp only
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, hs, hc, and_self]

private theorem response_row (u : Fin 6 → ℝ) (i : Fin 6) :
    (∑ j, (S_coul_6 i j : ℝ) * u j) = 2/5 * u i - 8/125 * ∑ j, u j := by
  simp [S_coul_6, apply_ite, sub_mul, Finset.sum_sub_distrib, ite_mul, ← Finset.mul_sum]

private theorem response_form (u : Fin 6 → ℝ) :
    (∑ i, ∑ j, u i * (S_coul_6 i j : ℝ) * u j) =
      2/5 * ∑ i, u i ^ 2 - 8/125 * (∑ i, u i)^2 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, response_row]
  simp only [mul_sub, Finset.sum_sub_distrib]
  conv_lhs =>
    congr
    · arg 2; ext i; rw [show u i * (2/5 * u i) = 2/5 * u i ^ 2 by ring]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Exact eigenmodes of the six-mode response. -/
theorem S_coul_6_eigenmodes :
    S_coul_6_real *ᵥ (fun _ => 1) = (fun _ => 2/125) ∧
    ∀ u : Fin 6 → ℝ, ∑ i, u i = 0 → S_coul_6_real *ᵥ u = (2/5 : ℝ) • u := by
  constructor
  · funext i
    change (∑ j, (S_coul_6 i j : ℝ) * 1) = 2/125
    rw [response_row (fun _ => (1 : ℝ))]
    norm_num
  · intro u hu
    funext i
    change (∑ j, (S_coul_6 i j : ℝ) * u j) = (2/5) * u i
    simp [response_row, hu]

/-- Explicit nonzero rational witnesses at both ends of the response band. -/
theorem S_coul_6_sharp :
    ∃ a b : Fin 6 → ℚ, a ≠ 0 ∧ b ≠ 0 ∧
      S_coul_6 *ᵥ a = (2/125 : ℚ) • a ∧ S_coul_6 *ᵥ b = (2/5 : ℚ) • b := by
  exact ⟨fun _ => 1, ![1,-1,0,0,0,0], by decide +kernel⟩

/-- The response is coercive with constant `2/125`. -/
theorem S_coul_6_coercive (u : Fin 6 → ℝ) :
    2/125 * ∑ i, (u i)^2 ≤ ∑ i, ∑ j, u i * (S_coul_6 i j : ℝ) * u j := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 6 => (1 : ℝ)) u
  norm_num at h
  rw [response_form]
  linarith

/-- Upper bound `2/5` on the response form. -/
theorem S_coul_6_upper_bound (u : Fin 6 → ℝ) :
    (∑ i, ∑ j, u i * (S_coul_6 i j : ℝ) * u j) ≤ 2/5 * ∑ i, (u i)^2 := by
  rw [response_form]
  nlinarith [sq_nonneg (∑ i, u i)]

/-- Sharp finite-model quantitative Hohenberg–Kohn constant `2/125`. -/
theorem S_coul_6_quantitative_hk (u : Fin 6 → ℝ) :
    (2/125 : ℝ)^2 * ∑ i, (u i)^2 ≤ ∑ i, (∑ j, (S_coul_6 i j : ℝ) * u j)^2 := by
  let v := fun i => ∑ j, (S_coul_6 i j : ℝ) * u j
  change _ ≤ ∑ i, (v i)^2
  have lo := S_coul_6_coercive u
  simp_rw [mul_assoc, ← Finset.mul_sum] at lo
  change _ ≤ ∑ i, u i * v i at lo
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hn : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · apply le_of_mul_le_mul_left (a := ∑ i, u i ^ 2) _ hp
    calc
      _ = ((2/125 : ℝ) * ∑ i, u i^2)^2 := by ring
      _ ≤ (∑ i, u i * v i)^2 := by gcongr
      _ ≤ _ := h

/-- Containment in the comparison band from the attained density extrema. -/
theorem S_coul_6_weyl_band :
    (0 : ℝ) < 2/125 ∧ ∃ θmin θmax,
      IsLeast (Set.range starDensity) (starDensity θmin) ∧
      IsGreatest (Set.range starDensity) (starDensity θmax) ∧
      starDensity θmin = 0 ∧ starDensity θmax = 27/5 ∧
      Set.Icc (2/125 : ℝ) (2/5) ⊆ Set.Icc (2 * starDensity θmin) (2 * starDensity θmax) := by
  obtain ⟨bounds, ⟨a, ha⟩, ⟨b, hb⟩⟩ := starDensity_extrema
  refine ⟨by norm_num, a, b, ⟨⟨a, rfl⟩, ?_⟩, ⟨⟨b, rfl⟩, ?_⟩, ha, hb, ?_⟩
  · rintro _ ⟨θ, rfl⟩
    exact ha.trans_le (bounds θ).1
  · rintro _ ⟨θ, rfl⟩
    exact (bounds θ).2.trans_eq hb.symm
  · rw [ha, hb]
    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)

/-- The rational representative divided by its Euclidean norm. -/
def psiGround (i : Fin 7) : ℝ := (groundStar i : ℝ) / Real.sqrt 15

/-- The normalized rational ground state is an eigenvector with eigenvalue `-1`. -/
theorem H_coul_7_normalized_ground :
    (H_coul_7.map (Rat.castHom ℝ)) *ᵥ psiGround = (-1 : ℝ) • psiGround ∧
    ∑ i, (psiGround i)^2 = 1 := by
  have h15 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
  constructor
  · funext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, H_coul_7, groundStar,
      psiGround, Matrix.map_apply] <;> ring
  · norm_num [psiGround, groundStar, Fin.sum_univ_succ, div_pow, h15]

/-- The phases of the seven basis waves at a point of the torus. -/
def starPhase (θ : Fin 3 → Real.Angle) : Fin 7 → Real.Angle :=
  ![0, θ 0, -θ 0, θ 1, -θ 1, θ 2, -θ 2]

/-- The squared modulus of the synthesized orbital equals the star density. -/
theorem starDensity_from_ground (θ : Fin 3 → Real.Angle) :
    (∑ i, psiGround i * (starPhase θ i).cos)^2 +
    (∑ i, psiGround i * (starPhase θ i).sin)^2 = starDensity θ := by
  have h15 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
  simp [starPhase, psiGround, groundStar, starDensity, Fin.sum_univ_succ]
  field_simp
  linear_combination (norm := ring_nf)
    (3 + 2 * ((θ 0).cos + (θ 1).cos + (θ 2).cos))^2 * (-h15)

/-- Squared momentum of an integer wave vector. -/
def momentumSq (k : ℤ × ℤ × ℤ) : ℤ := k.1^2 + k.2.1^2 + k.2.2^2

/-- Potential truncation and kinetic energy expressed directly in momentum coordinates. -/
theorem H_coul_7_fourier (i j : Fin 7) :
    H_coul_7 i j =
      (if i = j then ((momentumSq (starMode i) : ℚ)/2) else 0) +
      (if momentumSq (starMode i - starMode j) = 1 then -1/2 else 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel


/-! ### Complex ground state and projector decomposition -/

/-- Excited-state rank-one projector of the star. -/
def excitedProjector : Matrix (Fin 7) (Fin 7) ℚ := fun i j => excitedStar i * excitedStar j / 10

/-- Projector decomposition of the star Hamiltonian. -/
theorem H_coul_7_decomp :
    H_coul_7 = (1/2 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) -
      (3/2 : ℚ) • groundProjector + excitedProjector := by
  decide +kernel

/-- Real-cast representatives of the radial eigenvectors. -/
def groundStarR : Fin 7 → ℝ := fun i => (groundStar i : ℝ)
def excitedStarR : Fin 7 → ℝ := fun i => (excitedStar i : ℝ)

/-- The normalized complex ground state of the star. -/
def psiGroundC : Fin 7 → ℂ := fun i => (psiGround i : ℂ)

private lemma re_star_dotProduct_one (φ : Fin 7 → ℂ) :
    (star φ ⬝ᵥ ((1 : Matrix (Fin 7) (Fin 7) ℂ) *ᵥ φ)).re = ∑ i, ‖φ i‖ ^ 2 := by
  rw [Matrix.one_mulVec]
  have h : star φ ⬝ᵥ φ = ((∑ i, ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private def rankOneC (g : Fin 7 → ℝ) (c : ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  fun i j => ((c * (g i * g j) : ℝ) : ℂ)

private lemma re_star_dotProduct_rankOne (g : Fin 7 → ℝ) (c : ℝ) (φ : Fin 7 → ℂ) :
    (star φ ⬝ᵥ (rankOneC g c) *ᵥ φ).re = c * ‖∑ i, (g i : ℂ) * φ i‖ ^ 2 := by
  let G : ℂ := ∑ j, (g j : ℂ) * φ j
  have hmv : ∀ i, ((rankOneC g c) *ᵥ φ) i = (c : ℂ) * (g i : ℂ) * G := by
    intro i
    simp only [Matrix.mulVec, dotProduct, rankOneC]
    calc
      (∑ j, ((c * (g i * g j) : ℝ) : ℂ) * φ j)
          = ∑ j, (c : ℂ) * (g i : ℂ) * ((g j : ℂ) * φ j) := by
            apply Finset.sum_congr rfl
            intro j _
            push_cast
            ring
      _ = (c : ℂ) * (g i : ℂ) * G := by
            rw [← Finset.mul_sum]
  have hstar : star G = ∑ i, (g i : ℂ) * star (φ i) := by
    rw [Complex.star_def]
    dsimp only [G]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, Complex.conj_ofReal]
  have hdot : star φ ⬝ᵥ (fun i => (c : ℂ) * (g i : ℂ) * G) =
      (c : ℂ) * (star G * G) := by
    have h1 : star φ ⬝ᵥ (fun i => (c : ℂ) * (g i : ℂ) * G) =
        ∑ i, (c : ℂ) * ((g i : ℂ) * star (φ i)) * G := by
      simp only [dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h2 : (∑ i, (c : ℂ) * ((g i : ℂ) * star (φ i)) * G) =
        (c : ℂ) * (∑ i, (g i : ℂ) * star (φ i)) * G := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
    have h3 : (c : ℂ) * (∑ i, (g i : ℂ) * star (φ i)) * G = (c : ℂ) * (star G * G) := by
      rw [hstar]
      ring
    rw [h1, h2, h3]
  have hdot' : star φ ⬝ᵥ (rankOneC g c) *ᵥ φ =
      star φ ⬝ᵥ (fun i => (c : ℂ) * (g i : ℂ) * G) := by
    congr 1
    funext i
    exact hmv i
  rw [hdot', hdot]
  have hG : star G * G = ((‖G‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hc : (c : ℂ) * ((‖G‖ ^ 2 : ℝ) : ℂ) = ((c * ‖G‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hG, hc, Complex.ofReal_re]

private lemma groundProjector_map_eq (i j : Fin 7) :
    groundProjector.map (Rat.castHom ℂ) i j =
      ((1/15 * (groundStarR i * groundStarR j) : ℝ) : ℂ) := by
  simp only [Matrix.map_apply, groundProjector, groundStarR]
  norm_num
  ring

private lemma excitedProjector_map_eq (i j : Fin 7) :
    excitedProjector.map (Rat.castHom ℂ) i j =
      ((1/10 * (excitedStarR i * excitedStarR j) : ℝ) : ℂ) := by
  simp only [Matrix.map_apply, excitedProjector, excitedStarR]
  norm_num
  ring

private lemma map_rat_add (A B : Matrix (Fin 7) (Fin 7) ℚ) :
    (A + B).map (Rat.castHom ℂ) = A.map (Rat.castHom ℂ) + B.map (Rat.castHom ℂ) := by
  ext i j
  simp [Matrix.map_apply]

private lemma map_rat_sub (A B : Matrix (Fin 7) (Fin 7) ℚ) :
    (A - B).map (Rat.castHom ℂ) = A.map (Rat.castHom ℂ) - B.map (Rat.castHom ℂ) := by
  ext i j
  simp [Matrix.map_apply]

private lemma map_rat_smul (c : ℚ) (A : Matrix (Fin 7) (Fin 7) ℚ) :
    (c • A).map (Rat.castHom ℂ) = (c : ℂ) • A.map (Rat.castHom ℂ) := by
  ext i j
  simp [Matrix.map_apply]

private lemma map_rat_one :
    (1 : Matrix (Fin 7) (Fin 7) ℚ).map (Rat.castHom ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma H_coul_7_map_decomp :
    H_coul_7.map (Rat.castHom ℂ) =
      (1/2 : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) -
        (3/2 : ℂ) • groundProjector.map (Rat.castHom ℂ) +
        excitedProjector.map (Rat.castHom ℂ) := by
  rw [H_coul_7_decomp, map_rat_add, map_rat_sub, map_rat_smul, map_rat_smul, map_rat_one]
  norm_num

private lemma re_star_dotProduct_H_coul_7 (φ : Fin 7 → ℂ) :
    (star φ ⬝ᵥ (H_coul_7.map (Rat.castHom ℂ)) *ᵥ φ).re =
      1/2 * (∑ i, ‖φ i‖ ^ 2) -
        (3/2) * ((1/15) * ‖∑ i, (groundStarR i : ℂ) * φ i‖ ^ 2) +
        (1/10) * ‖∑ i, (excitedStarR i : ℂ) * φ i‖ ^ 2 := by
  rw [H_coul_7_map_decomp]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  rw [Complex.add_re, Complex.sub_re]
  have hsmul1 : ((1/2 : ℂ) • (star φ ⬝ᵥ φ)).re = 1/2 * (star φ ⬝ᵥ φ).re := by
    simp
  have hsmul2 : ((3/2 : ℂ) • (star φ ⬝ᵥ groundProjector.map (Rat.castHom ℂ) *ᵥ φ)).re =
      (3/2) * (star φ ⬝ᵥ groundProjector.map (Rat.castHom ℂ) *ᵥ φ).re := by
    simp
  rw [hsmul1, hsmul2]
  have hgp : (star φ ⬝ᵥ groundProjector.map (Rat.castHom ℂ) *ᵥ φ).re =
      (1/15) * ‖∑ i, (groundStarR i : ℂ) * φ i‖ ^ 2 := by
    have hm : groundProjector.map (Rat.castHom ℂ) = rankOneC groundStarR (1/15) := by
      ext i j
      exact groundProjector_map_eq i j
    rw [hm]
    exact re_star_dotProduct_rankOne groundStarR (1/15) φ
  have hep : (star φ ⬝ᵥ excitedProjector.map (Rat.castHom ℂ) *ᵥ φ).re =
      (1/10) * ‖∑ i, (excitedStarR i : ℂ) * φ i‖ ^ 2 := by
    have hm : excitedProjector.map (Rat.castHom ℂ) = rankOneC excitedStarR (1/10) := by
      ext i j
      exact excitedProjector_map_eq i j
    rw [hm]
    exact re_star_dotProduct_rankOne excitedStarR (1/10) φ
  have hone : (star φ ⬝ᵥ φ).re = ∑ i, ‖φ i‖ ^ 2 := by
    simpa using re_star_dotProduct_one φ
  rw [hgp, hep, hone]

private lemma star_ground_cauchy (φ : Fin 7 → ℂ) :
    ‖∑ i, (groundStarR i : ℂ) * φ i‖ ^ 2 ≤ 15 * ∑ i, ‖φ i‖ ^ 2 := by
  have htri : ‖∑ i, (groundStarR i : ℂ) * φ i‖ ≤
      ∑ i, |groundStarR i| * ‖φ i‖ := by
    calc
      ‖∑ i, (groundStarR i : ℂ) * φ i‖ ≤ ∑ i, ‖(groundStarR i : ℂ) * φ i‖ :=
        norm_sum_le _ _
      _ = ∑ i, |groundStarR i| * ‖φ i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 7 => |groundStarR i|) (fun i => ‖φ i‖)
  have hSq : (∑ i : Fin 7, |groundStarR i| ^ 2) = 15 := by
    simp only [sq_abs, groundStarR, Fin.sum_univ_succ, groundStar]
    norm_num
  have hsq : (∑ i, |groundStarR i| * ‖φ i‖) ^ 2 ≤ 15 * ∑ i, ‖φ i‖ ^ 2 := by
    rw [← hSq]
    exact hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq

private lemma star_ground_energy_ge (φ : Fin 7 → ℂ)
    (hS : ∑ i, ‖φ i‖ ^ 2 = 1) :
    (-1 : ℝ) ≤ (star φ ⬝ᵥ (H_coul_7.map (Rat.castHom ℂ)) *ᵥ φ).re := by
  rw [re_star_dotProduct_H_coul_7]
  have hG := star_ground_cauchy φ
  have hE : 0 ≤ ‖∑ i, (excitedStarR i : ℂ) * φ i‖ ^ 2 := sq_nonneg _
  have h1 : (3/2 : ℝ) * ((1/15) * ‖∑ i, (groundStarR i : ℂ) * φ i‖ ^ 2) ≤
      (1/10) * (15 * ∑ i, ‖φ i‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 1/10)
    nlinarith
  nlinarith [hS, hE, h1]

private lemma H_coul_7_cast_eq :
    H_coul_7.map (Rat.castHom ℂ) =
      (H_coul_7.map (Rat.castHom ℝ)).map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply]
  rfl

private lemma map_ofReal_mulVec (A : Matrix (Fin 7) (Fin 7) ℝ) (x : Fin 7 → ℝ) :
    (A.map Complex.ofReal) *ᵥ (fun i => (x i : ℂ)) =
      fun i => ((A *ᵥ x) i : ℂ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul]

/-- The complex-cast star Hamiltonian has the normalized ground state `psiGroundC` with
eigenvalue `-1` and variational lower bound `-1`. -/
theorem H_coul_7_groundState :
    FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.Hermitian.IsGroundState
      (H_coul_7.map (Rat.castHom ℂ)) (fun _ => 0) psiGroundC (-1) := by
  have hnorm : ∑ i, ‖psiGroundC i‖ ^ 2 = 1 := by
    have h := H_coul_7_normalized_ground.2
    simp only [psiGroundC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact h
  have heig : (H_coul_7.map (Rat.castHom ℂ)) *ᵥ psiGroundC = (-1 : ℂ) • psiGroundC := by
    have h := H_coul_7_normalized_ground.1
    rw [H_coul_7_cast_eq]
    rw [show psiGroundC = (fun i => (psiGround i : ℂ)) from rfl]
    rw [map_ofReal_mulVec]
    rw [h]
    funext i
    simp
  refine ⟨hnorm, ?_, ?_⟩
  · simpa [FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.Hermitian.hamiltonian] using heig
  · intro φ hφ
    have hham : FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.Hermitian.hamiltonian
        (H_coul_7.map (Rat.castHom ℂ)) (fun _ => 0) = H_coul_7.map (Rat.castHom ℂ) := by
      simp [FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.Hermitian.hamiltonian]
    unfold FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.Hermitian.energy
      FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.Hermitian.expectation
    rw [hham]
    have hφ' : ∑ i, ‖φ i‖ ^ 2 = 1 := by
      simpa [FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.Hermitian.density] using hφ
    simpa using star_ground_energy_ge φ hφ' 

end FormalChemResearch.CoulombHKVRep.Certificate.Star
