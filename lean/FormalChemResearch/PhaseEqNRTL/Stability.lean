module

public import FormalChemResearch.PhaseEqNRTL.Curvature
public import FormalChem.Foundations.SeparationAndTangent
public import Chemlib.Thermodynamics.LeverRule

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open FormalChem.Foundations.SeparationAndTangent
variable {y : Amounts n} {d b : ℝ} {k : ℕ} {a : Amounts k} {p : Fin k → Amounts n}

theorem segment_identity (x y : Amounts n) (s : ℝ) :
    x + s • (y-x) = (1-s) • x + s • y := by
  rw [sub_smul, one_smul, smul_sub]; abel

theorem segment_mem (hx : x ∈ OpenSimplex n) (hy : y ∈ OpenSimplex n)
    {s : ℝ} (hs : s ∈ Icc 0 1) : x+s • (y-x) ∈ OpenSimplex n := by
  rw [segment_identity]
  exact convex_openSimplex n hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)

theorem strict_segment (H : NRTLConvexityBound τ G d b) (hg : ∀ i j, 0 < G i j)
    (small : 2*(1+d)*b < 1) (hx : x ∈ OpenSimplex n) (hy : y ∈ OpenSimplex n)
    (hne : x ≠ y) : StrictConvexOn ℝ (Icc 0 1) (nrtlLine τ G x (y-x)) := by
  have sx : ∑ i, x i = 1 := hx.2
  have sy : ∑ i, y i = 1 := hy.2
  have hv : ∑ i, (y-x) i = 0 := by simp [Finset.sum_sub_distrib, sx, sy]
  apply strictConvexOn_of_deriv2_pos' (convex_Icc ..)
  · intro s hs
    exact (first_path hg sx hv (segment_mem hx hy hs).1).continuousAt.continuousWithinAt
  · intro s hs
    have hz := segment_mem hx hy hs
    change 0 < deriv (deriv _) s
    rw [(nrtl_line_hasDerivAt_deriv hg sx hv hz.1).deriv]
    exact nrtl_curvature_pos_of_bound H hg small hz hv (sub_ne_zero.mpr hne.symm)

theorem nrtlGmix_strictConvexOn_of_bound (H : NRTLConvexityBound τ G d b)
    (hg : ∀ i j, 0 < G i j) (small : 2*(1+d)*b < 1) :
    StrictConvexOn ℝ (OpenSimplex n) (nrtlGmix τ G) := by
  refine ⟨convex_openSimplex n, ?_⟩
  intro u hu w hw hne r s hr hs hsum
  have h := (strict_segment H hg small hu hw hne).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_ne_one hr hs hsum
  simpa [nrtlLine, segment_identity, show 1-s = r by linarith] using h

theorem nrtl_no_phase_split_of_bound (H : NRTLConvexityBound τ G d b)
    (hg : ∀ i j, 0 < G i j) (small : 2*(1+d)*b < 1) :
    ¬ IsPhaseSplit (nrtlGmix τ G) k a p x :=
  StrictConvexOn_no_phase_split (nrtlGmix_strictConvexOn_of_bound H hg small)

theorem nrtl_no_common_tangent_of_bound (H : NRTLConvexityBound τ G d b)
    (hg : ∀ i j, 0 < G i j) (small : 2*(1+d)*b < 1) :
    ¬ IsCommonTangentEquilibrium (nrtlChemPot τ G) x y := by
  intro he
  have hc := strict_segment H hg small he.left he.right he.distinct
  let f := nrtlLine τ G x (y-x)
  let m := ∑ i, (y-x) i * nrtlChemPot τ G x i
  have line (s : ℝ) : f 0 + m*(s-0) =
      ∑ i, (x+s • (y-x)) i * nrtlChemPot τ G x i := by
    have hz : f 0 = nrtlGmix τ G x := by simp [f,nrtlLine]
    rw [hz, ← nrtl_euler hg he.left.1]
    simp only [m, Finset.sum_mul, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have lower (s : ℝ) (hs : s ∈ Icc 0 1) : f 0 + m*(s-0) ≤ f s := by
    have hz := segment_mem he.left he.right hs
    have t := he.support _ hz
    rw [tpdFromChemPot] at t
    simp only [mul_sub, Finset.sum_sub_distrib, nrtl_euler hg hz.1] at t
    rw [line]
    exact sub_nonneg.mp t
  have touch : f 1 = f 0 + m*(1-0) := by
    rw [line]
    simp only [f, nrtlLine, Function.comp_apply, one_smul, add_sub_cancel, he.contact]
    exact (nrtl_euler hg he.right.1).symm
  have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have eq := common_tangent_affine_on_mixtures hc.convexOn h₀ h₁ lower touch
    (t := 1/2) (by constructor <;> norm_num)
  exact (hc.2 h₀ h₁ zero_ne_one (by norm_num : (0:ℝ) < 1-1/2)
    (by norm_num : (0:ℝ) < 1/2) (by ring)).ne eq

variable [Nonempty (Fin n)]

theorem nrtl_no_phase_split_of_column_oscillation (hg : ∀ i j, 0 < G i j)
    (small : 2*(1+nrtlColumnD G)*nrtlColumnB τ G < 1) :
    ¬ IsPhaseSplit (nrtlGmix τ G) k a p x :=
  nrtl_no_phase_split_of_bound (nrtl_bound_of_column_oscillation hg) hg small

theorem nrtl_no_common_tangent_of_column_oscillation (hg : ∀ i j, 0 < G i j)
    (small : 2*(1+nrtlColumnD G)*nrtlColumnB τ G < 1) :
    ¬ IsCommonTangentEquilibrium (nrtlChemPot τ G) x y :=
  nrtl_no_common_tangent_of_bound (nrtl_bound_of_column_oscillation hg) hg small
