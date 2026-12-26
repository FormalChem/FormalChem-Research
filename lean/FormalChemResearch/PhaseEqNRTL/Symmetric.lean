module

public import FormalChemResearch.PhaseEqNRTL.Stability

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

def symmetricTable (n : ℕ) (diag off : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then diag else off

abbrev nrtlSymTau (n : ℕ) := symmetricTable n 0
abbrev nrtlSymG (n : ℕ) := symmetricTable n 1

theorem nrtl_symmetric_matrix (n : ℕ) (a t : ℝ) :
    nrtlGMatrix (nrtlSymTau n a) (nrtlSymTau n t) = nrtlSymG n (Real.exp (-(a*t))) := by
  ext i j
  by_cases h : i = j <;> simp [nrtlGMatrix,nrtlSymTau,nrtlSymG,symmetricTable,h]

theorem nrtl_symmetric_curvature_parameters {q t : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (ht : 0 ≤ t) :
    NRTLConvexityBound (nrtlSymTau n t) (nrtlSymG n q) ((1-q)/(2*q)) (t/(2*q)) := by
  have hq' := sub_nonneg.mpr hu
  have scale {r : ℝ} (hr : 0 ≤ r) (i m : Fin n) :
      r ≤ 2 * (r / (2*q)) * nrtlSymG n q m i := by
    have le : q ≤ nrtlSymG n q m i := by
      simp only [nrtlSymG,symmetricTable,Matrix.of_apply]; split <;> first | assumption | exact le_rfl
    calc
      r = 2 * (r / (2*q)) * q := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · intro i j k m
    apply le_trans _ (scale hq' i m)
    simp only [nrtlSymG, symmetricTable, Matrix.of_apply]
    split_ifs <;> linarith
  · intro i j k l m
    apply le_trans _ (scale ht i m)
    simp only [nrtlSymTau, nrtlSymG, symmetricTable, Matrix.of_apply]
    split_ifs <;> nlinarith [mul_nonneg hq.le ht, mul_nonneg hq' ht]

abbrev calibratedTau := nrtlSymTau 3 (3/4)
abbrev calibratedG := nrtlGMatrix (nrtlSymTau 3 (1/5)) calibratedTau

theorem nrtl_ternary_three_quarters_bound :
    let q := Real.exp (-(3/20))
    NRTLConvexityBound calibratedTau calibratedG ((1-q)/(2*q)) ((3/4)/(2*q)) ∧
      2*(1+(1-q)/(2*q))*((3/4)/(2*q)) < 1 := by
  let q := Real.exp (-(3/20))
  have hq : 0 < q := Real.exp_pos _
  have lower : 17/20 ≤ q := by unfold q; linarith [Real.add_one_le_exp (-(3/20:ℝ))]
  have he : calibratedG = nrtlSymG 3 q := by
    unfold calibratedG calibratedTau q
    rw [nrtl_symmetric_matrix]; norm_num
  rw [he]
  refine ⟨nrtl_symmetric_curvature_parameters hq (Real.exp_le_one_iff.mpr (by norm_num))
    (by norm_num), ?_⟩
  change 2*(1+(1-q)/(2*q))*((3/4)/(2*q)) < 1
  field_simp
  nlinarith [sq_nonneg (q - 17/20)]

theorem nrtl_ternary_three_quarters_strictConvex :
    StrictConvexOn ℝ (OpenSimplex 3) (nrtlGmix calibratedTau calibratedG) :=
  nrtlGmix_strictConvexOn_of_bound nrtl_ternary_three_quarters_bound.1
    (fun _ _ => Real.exp_pos _) nrtl_ternary_three_quarters_bound.2

theorem nrtl_ternary_three_quarters_no_phase_split {k : ℕ} {a : Amounts k}
    {p : Fin k → Amounts 3} {z : Amounts 3} :
    ¬ IsPhaseSplit (nrtlGmix calibratedTau calibratedG) k a p z :=
  StrictConvexOn_no_phase_split nrtl_ternary_three_quarters_strictConvex

theorem nrtl_ternary_three_quarters_no_common_tangent {w z : Amounts 3} :
    ¬ IsCommonTangentEquilibrium (nrtlChemPot calibratedTau calibratedG) w z :=
  nrtl_no_common_tangent_of_bound nrtl_ternary_three_quarters_bound.1
    (fun _ _ => Real.exp_pos _) nrtl_ternary_three_quarters_bound.2

theorem binary_margules (t u : ℝ) :
    nrtlExcess (nrtlSymTau 2 t) (nrtlSymG 2 1) ![u,1-u] =
      margulesEnergy (2*t) u (1-u) ∧
    u * deriv (fun y => Real.log (margulesGammaOne (2*t) y)) u +
      (1-u) * deriv (fun y => Real.log (margulesGammaTwo (2*t) y)) u = 0 := by
  refine ⟨?_, margules_gibbsDuhem _ _⟩
  rw [(margules_logCoefficients _ _).1]
  simp [nrtlExcess, ratio, columnMoment, nrtlNum, nrtlSymTau, nrtlSymG, symmetricTable,
    Fin.sum_univ_two, show u+(1-u) = 1 by ring]
  ring

theorem binary_curvature (t u : ℝ) (hu : u ∈ Ioo 0 1) :
    deriv (deriv (nrtlLine (nrtlSymTau 2 t) (nrtlSymG 2 1) ![u,1-u] ![1,-1])) 0 =
      1/u + 1/(1-u) - 4*t := by
  have hx : ![u,1-u] ∈ OpenSimplex 2 := by
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i
      · exact hu.1
      · exact sub_pos.mpr hu.2
    · change ∑ i, ![u,1-u] i = 1
      simp [Fin.sum_univ_two]
  have hg : ∀ i j, 0 < nrtlSymG 2 1 i j := by simp [nrtlSymG,symmetricTable]
  rw [nrtl_second_deriv hg hx (by norm_num [Fin.sum_univ_two])]
  simp [nrtlExcessSecondDeriv, residual, columnMoment, nrtlNum, nrtlSymTau, nrtlSymG,
    symmetricTable, Fin.sum_univ_two, show u+(1-u) = 1 by ring]
  ring

theorem binary_threshold (t : ℝ) :
    (∀ u ∈ Ioo (0:ℝ) 1, 0 < 1/u + 1/(1-u) - 4*t) ↔ t < 1 := by
  constructor
  · intro h
    have h' := h (1/2) (by constructor <;> norm_num)
    norm_num at h'
    linarith
  · intro ht u hu
    have h : 0 < 1-u := sub_pos.mpr hu.2
    have h' := hu.1
    field_simp
    nlinarith [sq_nonneg (2*u-1), mul_pos (sub_pos.mpr ht) (mul_pos h' h)]
