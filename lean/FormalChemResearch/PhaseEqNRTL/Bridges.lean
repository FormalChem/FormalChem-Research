module

public import FormalChemResearch.PhaseEqNRTL.BinaryTK
public import Chemlib.Thermodynamics.NonidealSolution
public import FormalChem.Thermodynamics.MaxwellConstruction

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics
open LeverRule FormalChem.Thermodynamics.MaxwellConstruction

theorem nrtl_extensive : GibbsDuhem.ExtensiveOn (nrtlGmix τ G) (posOrthant n) :=
  ⟨orthant_open n,fun _ hx _ hc i => mul_pos hc (hx i),
    fun _ _ _ hc => nrtlGmix_homogeneous hc⟩

theorem nrtl_gibbsDuhem (hn : 0 < n) (hg : ∀ i j, 0 < G i j) {z : ℝ → Amounts n}
    {t : ℝ} {d : Amounts n} (hz : z t ∈ posOrthant n) (hd : HasDerivAt z v t)
    (hγ : ∀ i, HasDerivAt (fun s => Real.log (nrtlGamma τ G (z s) i)) (d i) t) :
    ∑ i, z t i * (deriv (fun s => Real.log (moleFraction (z s) i)) t + d i) = 0 := by
  have m : ModelAssumptions (nrtlExcess τ G) (posOrthant n) (1*1) := by
    simpa using nrtl_model (τ := τ) hg
  have fit : ∀ y ∈ posOrthant n, FitsExcess (nrtlExcess τ G) (1*1) (nrtlGamma τ G) y :=
    fun _ h => by simpa using nrtl_fits (τ := τ) (G := G) h
  simpa [idealChemicalPotential,ChemicalPotential.chemicalPotential] using
    NonidealSolution.gibbsDuhem_isothermal_isobaric (R := 1) (T := 1) hn 0 m fit hz hd hγ

theorem nrtl_lever_energy [Nonempty (Fin n)] (hg : ∀ i j, 0 < G i j)
    (small : 2*(1+nrtlColumnD G)*nrtlColumnB τ G < 1)
    (hx : x ∈ OpenSimplex n) (hv : v ∈ OpenSimplex n)
    (i : Fin n) {r : ℝ} (hl : x i < r) (hr : r < v i) :
    let a := leverFractionL r (x i) (v i)
    overallVector a x v i = r ∧
      nrtlGmix τ G (overallVector a x v) < a*nrtlGmix τ G x + (1-a)*nrtlGmix τ G v := by
  have ne : x ≠ v := fun e => (hl.trans hr).ne (congrFun e i)
  have h := (hl.trans hr).ne'
  have cv := nrtlGmix_strictConvexOn_of_bound (nrtl_bound_of_column_oscillation hg) hg small
  exact ⟨leverFractionL_eq_overall h,cv.2 hx hv ne (leverFractionL_pos hl hr)
    (sub_pos.mpr (leverFractionL_lt_one hl hr)) (by ring)⟩

theorem tk_maxwell : ∃ a b q : ℝ, a ∈ Ioo 0 1 ∧ b ∈ Ioo 0 1 ∧ a < b ∧
    SupportingTangent tkProfile 0 1 q a b := by
  let f (t : ℝ) := tkProfile (projIcc 0 1 zero_le_one t)
  have fc : Continuous f := tk_cont.domRestrict.comp continuous_projIcc
  have e {t : ℝ} (ht : t ∈ Icc 0 1) : f t = tkProfile t := by simp [f,projIcc_of_mem _ ht]
  have gap : f (1/4) + f (3/4) < 2*f (1/2) := by
    rw [e (by constructor <;> norm_num),e (by constructor <;> norm_num),
      e (by constructor <;> norm_num)]
    exact tkWilson_binary_midpoint_violation
  obtain ⟨s,a,b,ha,hb,lt,ma,mb⟩ := binary_support fc gap
  have move (u : ℝ) (hu : u ∈ Icc 0 1) (m : IsMinOn (fun t => f t - s*t) (Icc 0 1) u) :
      u ∈ Ioo 0 1 ∧ HasDerivAt tkProfile s u ∧
      ∀ t ∈ Icc 0 1, tkProfile u-s*u ≤ tkProfile t-s*t := by
    have h : IsMinOn (fun t => tkProfile t-s*t) (Icc 0 1) u := by
      intro t ht
      change tkProfile u-s*u ≤ tkProfile t-s*t
      rw [← e hu,← e ht]
      exact m ht
    have ho := tk_interior hu h
    have hd := tk_derivative ho
    have eq := (h.isLocalMin (Icc_mem_nhds ho.1 ho.2)).hasDerivAt_eq_zero
      (hd.sub ((hasDerivAt_id' u).const_mul s))
    refine ⟨ho,?_,fun _ ht => h ht⟩
    convert hd using 1; linarith
  obtain ⟨oa,da,la⟩ := move a ha ma
  obtain ⟨ob,db,lb⟩ := move b hb mb
  refine ⟨a,b,-s,oa,ob,lt,by simpa using da,by simpa using db,?_,?_⟩
  · linarith [la b hb,lb a ha]
  · intro t ht; linarith [la t ht]
