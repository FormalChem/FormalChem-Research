module

public import FormalChemResearch.PhaseEqNRTL.Model

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics

theorem nrtl_hasFDerivAt (hn : 0 < n) (hg : ∀ i j, 0 < G i j) (hx : x ∈ posOrthant n) :
    HasFDerivAt (nrtlGmix τ G) (potentialDifferential (nrtlChemPot τ G x)) x := by
  obtain ⟨F,extF,dF,gradF,partF⟩ := exists_extensive_idealGibbs hn 1 1 0
  have same : gibbsMixing 1 1 =ᶠ[𝓝 x] F := by
    filter_upwards [(orthant_open n).mem_nhds hx] with y hy
    simpa [gibbsPure] using
      (gibbsMixing_of_extensive_chemicalPotentials extF dF hy (partF y hy)).symm
  have de := ((nrtl_model (τ := τ) hg).differentiable x hx).differentiableAt
    ((orthant_open n).mem_nhds hx)
  have h := ((gradF x hx).congr_of_eventuallyEq same).add de.hasFDerivAt
  suffices eq : potentialDifferential (nrtlChemPot τ G x) =
      potentialDifferential (idealChemicalPotential 1 1 0 x) + fderiv ℝ (nrtlExcess τ G) x by
    rw [eq]; exact h
  ext w
  have expansion : fderiv ℝ (nrtlExcess τ G) x w =
      ∑ i, partialExcess (nrtlExcess τ G) x i * w i := by
    calc
      _ = fderiv ℝ (nrtlExcess τ G) x (∑ i, w i • Pi.single i (1 : ℝ)) := by
        congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
      _ = _ := by simp [map_sum, partialExcess, mul_comm]
  simp [expansion, nrtlChemPot, add_mul, Finset.sum_add_distrib, idealChemicalPotential,
    ChemicalPotential.chemicalPotential]

def nrtlLine (τ G : Matrix (Fin n) (Fin n) ℝ) (x v : Amounts n) :=
  nrtlGmix τ G ∘ (fun t : ℝ => x + t • v)

theorem nrtl_line_hasDerivAt (hn : 0 < n) (hg : ∀ i j, 0 < G i j) {t : ℝ}
    (hp : x + t • v ∈ posOrthant n) :
    HasDerivAt (nrtlLine τ G x v) (∑ i, nrtlChemPot τ G (x+t • v) i * v i) t := by
  have path : HasDerivAt (fun r : ℝ => x + r • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  rw [← potentialDifferential_apply]
  exact (nrtl_hasFDerivAt hn hg hp).comp_hasDerivAt t path

def residual (τ G : Matrix (Fin n) (Fin n) ℝ) (x v : Amounts n) (i : Fin n) :=
  nrtlNum τ G v i - ratio τ G x i * columnMoment G v i

def nrtlExcessSecondDeriv (τ G : Matrix (Fin n) (Fin n) ℝ) (x v : Amounts n) :=
  2 * ∑ i, (v i - x i * (columnMoment G v i / columnMoment G x i)) *
    (residual τ G x v i / columnMoment G x i)

theorem moment_path (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => columnMoment A (x+s • v) i) (columnMoment A v i) t := by
  have E (s : ℝ) : columnMoment A (x+s • v) i = columnMoment A x i + s * columnMoment A v i := by
    simp [columnMoment, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  simp_rw [E]
  simpa using ((hasDerivAt_id t).mul_const (columnMoment A v i)).const_add (columnMoment A x i)

theorem ratio_path (hg : ∀ i j, 0 < G i j) {t : ℝ} (hp : x + t • v ∈ posOrthant n)
    (i : Fin n) : HasDerivAt (fun s : ℝ => ratio τ G (x+s • v) i)
      (residual τ G (x+t • v) v i / columnMoment G (x+t • v) i) t := by
  have hd := (den_pos hg hp i).ne'
  have dn : HasDerivAt (fun s : ℝ => nrtlNum τ G (x+s • v) i) (nrtlNum τ G v i) t :=
    moment_path (Matrix.of fun j k => τ j k * G j k) i t
  convert dn.div (moment_path G i t) hd using 1
  · rfl
  · unfold residual ratio
    field_simp

def slope (τ G : Matrix (Fin n) (Fin n) ℝ) (v y : Amounts n) (i : Fin n) :=
  v i * (Real.log (y i) + 1 + ratio τ G y i) +
    y i * (residual τ G y v i / columnMoment G y i)

theorem coord_path (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (x+s • v) i) (v i) t := by
  simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)

theorem first_path (hg : ∀ i j, 0 < G i j) (hs : ∑ i, x i = 1)
    (hv : ∑ i, v i = 0) {t : ℝ} (hp : x+t • v ∈ posOrthant n) :
    HasDerivAt (nrtlLine τ G x v) (∑ i, slope τ G v (x+t • v) i) t := by
  have norm (s : ℝ) : ∑ i, (x+s • v) i = 1 := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hv]
  unfold nrtlLine
  simp only [Function.comp_def, nrtlGmix, gibbsMixing, moleFraction, norm, div_one, one_mul,
    nrtlExcess, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h := coord_path (x := x) (v := v) i t
  convert ((Real.hasDerivAt_mul_log (hp i).ne').comp t h).add
    (h.mul (ratio_path (τ := τ) hg hp i)) using 1
  · rfl
  · unfold slope
    ring

theorem slope_path (hg : ∀ i j, 0 < G i j) {t : ℝ} (hp : x+t • v ∈ posOrthant n)
    (i : Fin n) : HasDerivAt (fun s : ℝ => slope τ G v (x+s • v) i)
      (v i ^ 2 / (x+t • v) i + 2 * ((v i - (x+t • v) i *
        (columnMoment G v i / columnMoment G (x+t • v) i)) *
        (residual τ G (x+t • v) v i / columnMoment G (x+t • v) i))) t := by
  have d := ratio_path (τ := τ) hg hp i
  have a := coord_path (x := x) (v := v) i t
  have ha := (hp i).ne'
  have hd := (den_pos hg hp i).ne'
  have r := (d.mul_const (columnMoment G v i)).const_sub (nrtlNum τ G v i)
  convert ((((a.log ha).add_const 1).add d).const_mul (v i)).add
    (a.mul (r.div (moment_path G i t) hd)) using 1
  · rfl
  · simp only [residual, Pi.div_apply]
    field_simp
    ring

theorem nrtl_line_hasDerivAt_deriv (hg : ∀ i j, 0 < G i j) (hs : ∑ i, x i = 1)
    (hv : ∑ i, v i = 0) {t : ℝ} (hp : x+t • v ∈ posOrthant n) :
    HasDerivAt (deriv (nrtlLine τ G x v))
      ((∑ i, v i ^ 2 / (x+t • v) i) + nrtlExcessSecondDeriv τ G (x+t • v) v) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => slope_path (τ := τ) hg hp i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  apply h.congr_of_eventuallyEq
  have hc : Continuous (fun s : ℝ => x+s • v) := by fun_prop
  filter_upwards [hc.continuousAt ((orthant_open n).mem_nhds hp)] with s h'
  exact (first_path hg hs hv h').deriv

theorem nrtl_second_deriv (hg : ∀ i j, 0 < G i j) (hx : x ∈ OpenSimplex n)
    (hv : ∑ i, v i = 0) :
    deriv (deriv (nrtlLine τ G x v)) 0 =
      (∑ i, v i ^ 2 / x i) + nrtlExcessSecondDeriv τ G x v := by
  have hp : x + (0 : ℝ) • v ∈ posOrthant n := by simpa using hx.1
  simpa using (nrtl_line_hasDerivAt_deriv (τ := τ) hg hx.2 hv hp).deriv
