module

public import Chemlib.Thermodynamics.ActivityCoefficients
public import Chemlib.Foundations.ChemicalSystemInstances
public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients
open Chemlib.Thermodynamics.IdealSolutionMixing

variable {n : ℕ}

def OpenSimplex (n : ℕ) : Set (Amounts n) :=
  posOrthant n ∩ {x | ∑ i, x i = 1}

theorem orthant_open (n : ℕ) : IsOpen (posOrthant n) := by
  have e : posOrthant n = ⋂ i, {x : Amounts n | x i > 0} := by
    ext; simp [posOrthant, gt_iff_lt]
  exact e.symm ▸ isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Ioi (0 : ℝ) (hx i) (hy i) ha hb hab

theorem convex_openSimplex (n : ℕ) : Convex ℝ (OpenSimplex n) := by
  apply (convex_posOrthant n).inter
  intro x hx y hy a b _ _ he
  change ∑ i, (a • x + b • y) i = 1
  change ∑ i, x i = 1 at hx
  change ∑ i, y i = 1 at hy
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy] using he

def tpdFromChemPot (μ : Amounts n → Amounts n) (w z : Amounts n) :=
  ∑ i, w i * (μ w i - μ z i)

def tpdFromGrad (g : Amounts n → ℝ) (μ : Amounts n → Amounts n) (w z : Amounts n) :=
  g w - g z - ∑ i, μ z i * (w - z) i

theorem tpdFromGrad_eq_tpdFromChemPot {g : Amounts n → ℝ} {μ : Amounts n → Amounts n}
    (euler : ∀ w ∈ posOrthant n, g w = ∑ i, w i * μ w i)
    {w z : Amounts n} (hw : w ∈ posOrthant n) (hz : z ∈ posOrthant n) :
    tpdFromGrad g μ w z = tpdFromChemPot μ w z := by
  simp only [tpdFromGrad, tpdFromChemPot, euler w hw, euler z hz, Pi.sub_apply,
    mul_sub, Finset.sum_sub_distrib, mul_comm]
  ring

structure IsPhaseSplit (g : Amounts n → ℝ) (k : ℕ) (a : Amounts k)
    (p : Fin k → Amounts n) (z : Amounts n) : Prop where
  positive : ∀ i, 0 < a i
  normalized : ∑ i, a i = 1
  interior : ∀ i, p i ∈ OpenSimplex n
  balance : ∑ i, a i • p i = z
  distinct : ∃ i j, p i ≠ p j
  favorable : ∑ i, a i * g (p i) ≤ g z

structure IsCommonTangentEquilibrium (μ : Amounts n → Amounts n) (x y : Amounts n) : Prop where
  left : x ∈ OpenSimplex n
  right : y ∈ OpenSimplex n
  distinct : x ≠ y
  contact : ∀ i, μ x i = μ y i
  support : ∀ w ∈ OpenSimplex n, 0 ≤ tpdFromChemPot μ w x

theorem StrictConvexOn_no_phase_split {g : Amounts n → ℝ}
    (hc : StrictConvexOn ℝ (OpenSimplex n) g) {k : ℕ} {a : Amounts k}
    {p : Fin k → Amounts n} {z : Amounts n} : ¬ IsPhaseSplit g k a p z := by
  intro s
  obtain ⟨i,j,h⟩ := s.distinct
  apply s.favorable.not_gt
  rw [← s.balance]
  exact hc.map_sum_lt (fun r _ => s.positive r) s.normalized (fun r _ => s.interior r)
    ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, h⟩
