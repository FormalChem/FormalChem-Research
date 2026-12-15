import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.CrossProduct

set_option autoImplicit false

/-! Finite certificates for the p shell, the two-site Bloch equations and the
seven-plane-wave star. Both the potential and the orbital basis are truncated
to the first Fourier star. The full point-nucleus Galerkin matrix also couples
distinct outer modes. Densities use Haar probability measure on the torus. -/

namespace W4_VRepTDDFT.CoulombCert

open Matrix
open scoped Matrix BigOperators ContDiff

noncomputable def purePShellMatrix (c : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (star (c i) * c j).re

private theorem pure_entry (c : Fin 3 → ℂ) (i j : Fin 3) :
    purePShellMatrix c i j = (c i).re * (c j).re + (c i).im * (c j).im := by
  simp [purePShellMatrix, Complex.mul_re]

theorem purePShellMatrix_symm (c : Fin 3 → ℂ) : (purePShellMatrix c).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, pure_entry, mul_comm]

theorem det_purePShellMatrix_eq_zero (c : Fin 3 → ℂ) : (purePShellMatrix c).det = 0 := by
  simp only [Matrix.det_fin_three, pure_entry]
  ring

theorem no_isotropic_pure_pshell_complex (c : Fin 3 → ℂ) (s : ℝ) (hs : s ≠ 0) :
    purePShellMatrix c ≠ s • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro h
  have hd := det_purePShellMatrix_eq_zero c
  simp [h, hs] at hd

/-- Use the cross product when nonzero. A null vector of the two rows
completed by a zero row gives a common perpendicular in the collinear case. -/
theorem purePShellQuadForm_degenerate (c : Fin 3 → ℂ) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∑ i, ∑ j, w i * purePShellMatrix c i j * w j = 0 := by
  let a := fun i => (c i).re
  let b := fun i => (c i).im
  have perp : ∃ w ≠ (0 : Fin 3 → ℝ), a ⬝ᵥ w = 0 ∧ b ⬝ᵥ w = 0 := by
    by_cases h : a ⨯₃ b = 0
    · let M : Matrix (Fin 3) (Fin 3) ℝ := ![a, b, 0]
      have hd : M.det = 0 := by rw [Matrix.det_fin_three]; simp [M]
      obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact ⟨w, hw, congrFun hMw 0, congrFun hMw 1⟩
    · exact ⟨_, h, dot_self_cross _ _, dot_cross_self _ _⟩
  obtain ⟨w, hw, ha, hb⟩ := perp
  refine ⟨w, hw, ?_⟩
  calc
    _ = (a ⬝ᵥ w)^2 + (b ⬝ᵥ w)^2 := by
      simp [pure_entry, dotProduct, Fin.sum_univ_three, a, b]
      ring
    _ = 0 := by simp [ha, hb]

/-- Time-dependent site potential difference v and constant hopping h. -/
def BlochOn (I : Set ℝ) (h : ℝ) (v x y z : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (-(v t * y t)) t ∧
    HasDerivAt y (-(2*h*z t) + v t*x t) t ∧ HasDerivAt z (2*h*y t) t

theorem lattice_bloch_branching_real {I : Set ℝ} {h t₀ : ℝ} {v x y z : ℝ → ℝ}
    (sol : BlochOn I h v x y z) (hx : x t₀ = 0) :
    BlochOn I h (-v) (-x) y z ∧ ((-x) t₀, y t₀, z t₀) = (x t₀, y t₀, z t₀) := by
  refine ⟨fun t ht => ?_, by simp [hx]⟩
  obtain ⟨dx, dy, dz⟩ := sol t ht
  exact ⟨by simpa using dx.neg, by simpa using dy, dz⟩

/-- A clock coordinate makes the smooth switch-on an autonomous vector field.
The hopping is one and the initial Bloch vector is (0,1,0). -/
private noncomputable def switchedField (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, -(expNegInvGlue (q 0) * q 2), -(2 * q 3) + expNegInvGlue (q 0) * q 1, 2 * q 2]

private theorem switchedField_smooth : ContDiff ℝ ∞ switchedField := by
  have hv : ContDiff ℝ ∞ (fun q : Fin 4 → ℝ => expNegInvGlue (q 0)) :=
    expNegInvGlue.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [switchedField] <;> fun_prop

/-- Both trajectories solve the ODE on a common open time interval, with
identical prehistory and density. Their smooth potentials differ at every
positive time and the switch-on is nonanalytic at the stitching time. -/
theorem lattice_bloch_smooth_switch :
    ContDiff ℝ ∞ expNegInvGlue ∧ ¬ AnalyticAt ℝ expNegInvGlue 0 ∧
    (∀ t > 0, expNegInvGlue t ≠ (-expNegInvGlue) t) ∧
    ∃ ε > (0 : ℝ), ∃ x y z : ℝ → ℝ,
      let I := Set.Ioo (-ε) ε
      (x 0, y 0, z 0) = (0, 1, 0) ∧
      (∀ t ∈ I, t ≤ 0 → x t = (-x) t ∧ expNegInvGlue t = (-expNegInvGlue) t) ∧
      ContDiffOn ℝ ∞ x I ∧ ContDiffOn ℝ ∞ y I ∧ ContDiffOn ℝ ∞ z I ∧
      BlochOn I 1 expNegInvGlue x y z ∧ BlochOn I 1 (-expNegInvGlue) (-x) y z := by
  refine ⟨expNegInvGlue.contDiff, expNegInvGlue.not_analyticAt_zero, fun t ht => ?_, ?_⟩
  · change expNegInvGlue t ≠ -expNegInvGlue t
    linarith [expNegInvGlue.pos_of_pos ht]
  let init : Fin 4 → ℝ := ![0, 0, 1, 0]
  obtain ⟨q, hq0, ε, hε, hq⟩ :=
    (switchedField_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt
      (x := init) |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let I := Set.Ioo (-ε) ε
  have hzero : 0 ∈ I := ⟨neg_lt_zero.mpr hε, hε⟩
  have ode (t : ℝ) (ht : t ∈ I) : HasDerivAt q (switchedField (q t)) t :=
    hq t (by simpa [I] using ht)
  have coord (t : ℝ) (ht : t ∈ I) (i : Fin 4) := hasDerivAt_pi.mp (ode t ht) i
  have clk (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s => q s 0) 1 t := coord t ht 0
  have clockEq : I.EqOn (fun s => q s 0) id :=
    isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun t ht => (clk t ht).differentiableAt.differentiableWithinAt)
      differentiable_id.differentiableOn
      (fun t ht => (clk t ht).deriv.trans (by simp)) hzero (by simp [hq0, init])
  have sol : BlochOn I 1 expNegInvGlue (fun t => q t 1) (fun t => q t 2) (fun t => q t 3) := by
    intro t ht
    have time : q t 0 = t := clockEq ht
    exact ⟨by simpa [switchedField, time] using coord t ht 1,
      by simpa [switchedField, time] using coord t ht 2,
      by simpa [switchedField] using coord t ht 3⟩
  have smooth : ContDiffOn ℝ ∞ q I := by
    apply contDiffOn_infty.mpr
    intro n
    have hd : DifferentiableOn ℝ q I :=
      fun t ht => (ode t ht).differentiableAt.differentiableWithinAt
    induction n with
    | zero => simpa using hd.continuousOn
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hd, by simp, ?_⟩
      exact (switchedField_smooth.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
        |>.comp_contDiffOn ih).congr (fun t ht => (ode t ht).deriv)
  have sc (i : Fin 4) := (contDiffOn_pi.mp smooth) i
  have hx0 : q 0 1 = 0 := by simp [hq0, init]
  refine ⟨ε, hε, _, _, _, ?_, ?_, sc 1, sc 2, sc 3, sol,
    (lattice_bloch_branching_real sol hx0).1⟩
  · simp [hq0, init]
  · intro t ht ht0
    have subI : Set.Icc t 0 ⊆ I := fun s hs =>
      ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hε⟩
    have heq := constant_of_has_deriv_right_zero ((sc 1).continuousOn.mono subI)
      (fun s hs => by
        have hh := (sol s (subI (Set.mem_Icc_of_Ico hs))).1
        simpa [expNegInvGlue.zero_of_nonpos hs.2.le] using
          hh.hasDerivWithinAt (s := Set.Ici s))
      0 (Set.right_mem_Icc.mpr ht0)
    change q t 1 = -(q t 1) ∧ expNegInvGlue t = -(expNegInvGlue t)
    simp [← heq, hx0, expNegInvGlue.zero_of_nonpos ht0]

/-- Integer momentum coordinates, in order 0,+x,-x,+y,-y,+z,-z. -/
def starMode : Fin 7 → ℤ × ℤ × ℤ :=
  ![(0,0,0), (1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]

def H_coul_7 : Matrix (Fin 7) (Fin 7) ℚ := fun i j =>
  if i = j then (if i = 0 then 0 else 1/2)
  else if i = 0 ∨ j = 0 then -1/2 else 0

/-- Rational representatives of the two radial eigenvectors. -/
def groundStar (i : Fin 7) : ℚ := if i = 0 then 3 else 1
def excitedStar (i : Fin 7) : ℚ := if i = 0 then -2 else 1

theorem H_coul_7_radial :
    H_coul_7 *ᵥ groundStar = (-1 : ℚ) • groundStar ∧
    H_coul_7 *ᵥ excitedStar = (3/2 : ℚ) • excitedStar ∧
    groundStar ⬝ᵥ groundStar = 15 ∧ excitedStar ⬝ᵥ excitedStar = 10 := by decide +kernel

/-- Columns are ground, five independent zero-sum shell differences, excited. -/
def starBasis : Matrix (Fin 7) (Fin 7) ℚ := fun i j =>
  if j = 0 then groundStar i else if j = 6 then excitedStar i
  else if i = j then 1 else if i = 6 then -1 else 0

def starEnergy (j : Fin 7) : ℚ := if j = 0 then -1 else if j = 6 then 3/2 else 1/2

private def dualStarBasis : Matrix (Fin 7) (Fin 7) ℚ := fun i j =>
  if i = 0 then groundStar j / 15 else if i = 6 then excitedStar j / 10
  else (if i = j then 1 else 0) - (if j = 0 then 0 else 1/6)

/-- Exact diagonalization, including multiplicities and completeness. -/
theorem H_coul_7_diagonalization :
    H_coul_7 * starBasis = starBasis * Matrix.diagonal starEnergy ∧
    ∃ L : Matrix (Fin 7) (Fin 7) ℚ, L * starBasis = 1 ∧ starBasis * L = 1 := by
  exact ⟨by decide +kernel, dualStarBasis, by decide +kernel, by decide +kernel⟩

theorem H_coul_7_gap :
    starEnergy 0 = -1 ∧ starEnergy 1 - starEnergy 0 = 3/2 ∧
    ∀ j : Fin 7, j ≠ 0 → 3/2 ≤ starEnergy j - starEnergy 0 := by decide +kernel

/-- Autocorrelation of the normalized orbital coefficients at a momentum transfer. -/
def densityFourier (k : ℤ × ℤ × ℤ) : ℚ :=
  (∑ i, ∑ j, if starMode i - starMode j = k then groundStar i * groundStar j else 0) / 15

theorem densityFourier_star :
    densityFourier 0 = 1 ∧ (∀ i : Fin 6, densityFourier (starMode i.succ) = 2/5) ∧
    (∀ i : Fin 6, densityFourier (2 • starMode i.succ) = 1/15) ∧
    (∀ i j : Fin 6, i.val / 2 ≠ j.val / 2 →
      densityFourier (starMode i.succ + starMode j.succ) = 2/15) := by decide +kernel

/-- Square of the synthesized real orbital (3+2 cos x+2 cos y+2 cos z)/√15. -/
noncomputable def starDensity (θ : Fin 3 → Real.Angle) : ℝ :=
  (3 + 2 * ∑ i, (θ i).cos)^2 / 15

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

/-- Projected multiplication of the unnormalized ground orbital by exp(i k·x). -/
def transitionStar : Matrix (Fin 7) (Fin 6) ℚ := fun i k =>
  ∑ j, if starMode i - starMode j = starMode k.succ then groundStar j else 0

def groundProjector : Matrix (Fin 7) (Fin 7) ℚ := fun i j => groundStar i * groundStar j / 15

def reducedResolvent : Matrix (Fin 7) (Fin 7) ℚ := fun i j =>
  let s := excitedStar i * excitedStar j / 10
  (2/3) * ((if i = j then 1 else 0) - groundProjector i j - s) + (2/5) * s

theorem reducedResolvent_certificate :
    (H_coul_7 + 1) * reducedResolvent = 1 - groundProjector ∧
    reducedResolvent *ᵥ groundStar = 0 ∧ reducedResolvent.IsSymm := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Static spectral response 2 Bᵀ R B, with the normalization 1/15. -/
def minusChi : Matrix (Fin 6) (Fin 6) ℚ :=
  (2/15 : ℚ) • (transitionStar.transpose * reducedResolvent * transitionStar)

/-- Kinetic symmetrization on the six outer modes (T = I/2). -/
def S_coul_6 : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  (if i = j then 2/5 else 0) - 8/125

theorem S_coul_6_response : S_coul_6 = (1/2 : ℚ) • minusChi := by decide +kernel

theorem S_coul_6_symm : S_coul_6.IsSymm := by decide +kernel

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

theorem S_coul_6_coercive (u : Fin 6 → ℝ) :
    2/125 * ∑ i, (u i)^2 ≤ ∑ i, ∑ j, u i * (S_coul_6 i j : ℝ) * u j := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 6 => (1 : ℝ)) u
  norm_num at h
  rw [response_form]
  linarith

theorem S_coul_6_upper_bound (u : Fin 6 → ℝ) :
    (∑ i, ∑ j, u i * (S_coul_6 i j : ℝ) * u j) ≤ 2/5 * ∑ i, (u i)^2 := by
  rw [response_form]
  nlinarith [sq_nonneg (∑ i, u i)]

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
noncomputable def psiGround (i : Fin 7) : ℝ := (groundStar i : ℝ) / Real.sqrt 15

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
noncomputable def starPhase (θ : Fin 3 → Real.Angle) : Fin 7 → Real.Angle :=
  ![0, θ 0, -θ 0, θ 1, -θ 1, θ 2, -θ 2]

theorem starDensity_from_ground (θ : Fin 3 → Real.Angle) :
    (∑ i, psiGround i * (starPhase θ i).cos)^2 +
    (∑ i, psiGround i * (starPhase θ i).sin)^2 = starDensity θ := by
  have h15 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
  simp [starPhase, psiGround, groundStar, starDensity, Fin.sum_univ_succ]
  field_simp
  linear_combination (norm := ring_nf)
    (3 + 2 * ((θ 0).cos + (θ 1).cos + (θ 2).cos))^2 * (-h15)

def momentumSq (k : ℤ × ℤ × ℤ) : ℤ := k.1^2 + k.2.1^2 + k.2.2^2

/-- Potential truncation and kinetic energy expressed directly in momentum coordinates. -/
theorem H_coul_7_fourier (i j : Fin 7) :
    H_coul_7 i j =
      (if i = j then ((momentumSq (starMode i) : ℚ)/2) else 0) +
      (if momentumSq (starMode i - starMode j) = 1 then -1/2 else 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end W4_VRepTDDFT.CoulombCert
