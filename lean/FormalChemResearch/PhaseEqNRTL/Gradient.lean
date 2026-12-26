module

public import FormalChemResearch.PhaseEqNRTL.BinaryRegular
public import FormalChemResearch.PhaseEqNRTL.Bridges

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics

theorem partial_excess_formula (hg : ∀ i j, 0 < G i j) (hx : x ∈ posOrthant n) (i : Fin n) :
    partialExcess (nrtlExcess τ G) x i = ratio τ G x i +
      ∑ j, x j * G i j / columnMoment G x j * (τ i j - ratio τ G x j) := by
  let e : Amounts n := Pi.single i 1
  have hp : x+(0:ℝ) • e ∈ posOrthant n := by simpa using hx
  have path : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have diff := ((nrtl_model (τ := τ) hg).differentiable _ hp).differentiableAt
    ((orthant_open n).mem_nhds hp)
  have first := diff.hasFDerivAt.comp_hasDerivAt 0 path
  have second := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (coord_path (x := x) (v := e) j 0).mul (ratio_path (τ := τ) hg hp j)
  have eq := first.unique second
  simp only [zero_smul,add_zero,Finset.sum_add_distrib] at eq
  unfold partialExcess
  rw [show (Pi.single i (1:ℝ) : Amounts n) = e from rfl,eq]
  have eval : ∑ j, e j * ratio τ G x j = ratio τ G x i := by
    simp [e,Pi.single_apply,ite_mul]
  rw [eval]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have impulse (A : Matrix (Fin n) (Fin n) ℝ) : columnMoment A e j = A i j := by
    simp [columnMoment,e,Pi.single_apply,mul_ite]
  rw [residual, nrtlNum, impulse, impulse, Matrix.of_apply]
  ring

theorem nrtl_explicit_chemical_potential (hg : ∀ i j, 0 < G i j)
    (hx : x ∈ posOrthant n) (i : Fin n) :
    nrtlChemPot τ G x i = Real.log (x i / ∑ j, x j) + ratio τ G x i +
      ∑ j, x j * G i j / columnMoment G x j * (τ i j - ratio τ G x j) := by
  rw [nrtlChemPot,partial_excess_formula hg hx,moleFraction,add_assoc]

theorem nrtlGmix_strictConvexOn_of_column_oscillation [Nonempty (Fin n)]
    (hg : ∀ i j, 0 < G i j) (h : 2*(1+nrtlColumnD G)*nrtlColumnB τ G < 1) :
    StrictConvexOn ℝ (OpenSimplex n) (nrtlGmix τ G) :=
  nrtlGmix_strictConvexOn_of_bound (nrtl_bound_of_column_oscillation hg) hg h

theorem nrtl_alpha_zero (τ : Matrix (Fin n) (Fin n) ℝ) (hx : x ∈ OpenSimplex n) :
    nrtlExcess τ (nrtlGMatrix 0 τ) x = ∑ i, x i * (∑ j, τ j i * x j) := by
  simp [nrtlExcess,ratio,nrtlNum,columnMoment,nrtlGMatrix,show ∑ i, x i = 1 from hx.2]

theorem nrtl_alpha_zero_binary (t u : ℝ) :
    nrtlGmix (nrtlSymTau 2 t) (nrtlGMatrix 0 (nrtlSymTau 2 t)) ![u,1-u] =
      binaryRegular (2*t) u := by
  have e : nrtlGMatrix 0 (nrtlSymTau 2 t) = nrtlSymG 2 1 := by
    ext i j; simp [nrtlGMatrix,nrtlSymG,symmetricTable]
  rw [e,nrtlGmix,(binary_margules t u).1]
  simp [binaryRegular,gibbsMixing,moleFraction,Fin.sum_univ_two,show u+(1-u) = 1 by ring]

theorem paper_sharp_witness :
    let z : Amounts 3 := ![1/2,1/4,1/4]
    let w : Amounts 3 := ![1/2,-1/4,-1/4]
    z ∈ OpenSimplex 3 ∧ ∑ i, w i = 0 ∧ w ≠ 0 ∧ (∑ i, |w i|)^2 = ∑ i, w i ^ 2 / z i := by
  norm_num [OpenSimplex,posOrthant,Fin.forall_fin_succ,Fin.sum_univ_three,funext_iff]
