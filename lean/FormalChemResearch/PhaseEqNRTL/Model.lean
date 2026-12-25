module

public import FormalChemResearch.PhaseEqNRTL.Domain

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Foundations

def nrtlGMatrix (α τ : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.of fun i j => Real.exp (-(α i j * τ i j))

def columnMoment (A : Matrix (Fin n) (Fin n) ℝ) (x : Amounts n) (i : Fin n) :=
  ∑ j, A j i * x j


def nrtlNum (τ G : Matrix (Fin n) (Fin n) ℝ) :=
  columnMoment (Matrix.of fun i j => τ i j * G i j)

def ratio (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Amounts n) (i : Fin n) :=
  nrtlNum τ G x i / columnMoment G x i

def nrtlExcess (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Amounts n) :=
  ∑ i, x i * ratio τ G x i

def nrtlGmix (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Amounts n) :=
  gibbsMixing 1 1 x + nrtlExcess τ G x

def nrtlGamma (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Amounts n) (i : Fin n) :=
  Real.exp (partialExcess (nrtlExcess τ G) x i)

def nrtlChemPot (τ G : Matrix (Fin n) (Fin n) ℝ) (x : Amounts n) (i : Fin n) :=
  Real.log (moleFraction x i) + partialExcess (nrtlExcess τ G) x i

theorem den_pos (hg : ∀ i j, 0 < G i j) (hx : x ∈ posOrthant n) (i : Fin n) :
    0 < columnMoment G x i := by
  let : Nonempty (Fin n) := ⟨i⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hg j i) (hx j)) Finset.univ_nonempty

theorem scale_moment (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (i : Fin n) :
    columnMoment A (c • x) i = c * columnMoment A x i := by
  simp [columnMoment, Finset.mul_sum, mul_left_comm]

theorem scale_excess {c : ℝ} (hc : 0 < c) :
    nrtlExcess τ G (c • x) = c * nrtlExcess τ G x := by
  simp only [nrtlExcess, ratio, nrtlNum, scale_moment, mul_div_mul_left _ _ hc.ne',
    Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem nrtlGmix_homogeneous {c : ℝ} (hc : 0 < c) :
    nrtlGmix τ G (c • x) = c * nrtlGmix τ G x := by
  rw [nrtlGmix, nrtlGmix, scale_excess hc, mul_add]
  simp [gibbsMixing, moleFraction, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne', mul_assoc]

theorem nrtlGmix_simplex (hx : x ∈ OpenSimplex n) :
    nrtlGmix τ G x = (∑ i, x i * Real.log (x i)) + nrtlExcess τ G x := by
  simp [nrtlGmix, gibbsMixing, moleFraction, show ∑ i, x i = 1 from hx.2]

theorem nrtl_model (hg : ∀ i j, 0 < G i j) :
    ModelAssumptions (nrtlExcess τ G) (posOrthant n) 1 := by
  refine ⟨orthant_open n, fun _ _ _ hc => scale_excess hc, ?_, one_pos⟩
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have dm (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      DifferentiableAt ℝ (fun y => columnMoment A y i) z := by
    unfold columnMoment
    fun_prop
  unfold nrtlExcess
  apply DifferentiableAt.fun_sum
  intro i _
  change DifferentiableAt ℝ (fun y : Amounts n => y i * (nrtlNum τ G y i / columnMoment G y i)) z
  have dn : DifferentiableAt ℝ (fun y => nrtlNum τ G y i) z := dm (Matrix.of fun j k => τ j k * G j k) i
  have hd := dm G i
  have hne := (den_pos hg hz i).ne'
  fun_prop (disch := assumption)

theorem nrtl_fits (hx : x ∈ posOrthant n) :
    FitsExcess (nrtlExcess τ G) 1 (nrtlGamma τ G) x := by
  intro i
  have a := moleFraction_pos hx i
  have b : 0 < nrtlGamma τ G x i := Real.exp_pos _
  refine ⟨Real.log, nrtlGamma τ G x i * moleFraction x i, 1, mul_pos b a, one_pos, a, ?_, ?_, ?_⟩
  · intro p hp
    simpa [one_div] using Real.hasDerivAt_log hp.ne'
  · simp [activityCoefficient, a.ne']
  · rw [Real.log_mul b.ne' a.ne']
    simp [nrtlGamma]

theorem nrtl_euler (hg : ∀ i j, 0 < G i j) (hx : x ∈ posOrthant n) :
    ∑ i, x i * nrtlChemPot τ G x i = nrtlGmix τ G x := by
  rw [nrtlGmix, excessGibbs_euler (nrtl_model hg) hx]
  simp [nrtlChemPot, mul_add, Finset.sum_add_distrib, gibbsMixing]

def nrtlState (τ G : Matrix (Fin n) (Fin n) ℝ) (hx : x ∈ OpenSimplex n) :
    ActivityMixtureState (Fin n) where
  amount := x
  nonneg i := (hx.1 i).le
  total_pos := by rw [show ∑ i, x i = 1 from hx.2]; exact one_pos
  standard := 0
  thermal := ⟨⟨1, one_pos⟩, ⟨1, one_pos⟩⟩
  a i := moleFraction x i * nrtlGamma τ G x i
  pos i := mul_pos (moleFraction_pos hx.1 i) (Real.exp_pos _)

theorem nrtl_activity_law (hx : x ∈ OpenSimplex n) (i : Fin n) :
    ChemicalMixture.chemPot (nrtlState τ G hx) i = nrtlChemPot τ G x i := by
  change 0 + 1 * 1 * Real.log (moleFraction x i * nrtlGamma τ G x i) = _
  unfold nrtlGamma
  rw [Real.log_mul (moleFraction_pos hx.1 i).ne' (Real.exp_pos _).ne']
  simp [nrtlChemPot]
