module

public import FormalChemResearch.PhaseEqNRTL.Gradient

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics Chemlib.Foundations

theorem mixture_energy (hg : ∀ i j, 0 < G i j) (hx : x ∈ OpenSimplex n) :
    ChemicalMixture.totalGibbs (nrtlState τ G hx) = nrtlGmix τ G x := by
  rw [ChemicalMixture.totalGibbs,← nrtl_euler hg hx.1]
  exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (nrtl_activity_law hx i)

theorem regPairEnergyModel (p : RegParams) :
    ModelAssumptions (nrtlExcess p.table unitWeights) (posOrthant 3) 1 ∧
      ∀ z ∈ OpenSimplex 3, interaction p z =
        ∑ i, z i * Real.log (nrtlGamma p.table unitWeights z i) := by
  have m := nrtl_model (τ := p.table) (G := unitWeights) (fun _ _ => one_pos)
  refine ⟨m,fun z hz => ?_⟩
  have e : nrtlExcess p.table unitWeights z = interaction p z :=
    add_left_cancel ((nrtlGmix_simplex hz).symm.trans (regSolGmix_simplex p hz.2))
  simpa [e,moleFraction,show ∑ i, z i = 1 from hz.2] using
    molarExcessGibbs m hz.1 (nrtl_fits hz.1)

theorem regCenter_spinodal (r : ℝ) :
    regSpinodalPoly (.sym r) nrtlCenter = (3-r)^2/9 := by
  simp [regSpinodalPoly,interaction,RegParams.sym,nrtlCenter]
  ring

theorem regIso_restriction (a b s m : ℝ) :
    let u := s*(1+m)/2
    let v := s*(1-m)/2
    regSolGmix ⟨a,b,a⟩ ![1-s,u,v] =
      (1-s)*Real.log (1-s)+u*Real.log u+v*Real.log v+a*s*(1-s)+b*s^2*(1-m^2)/4 := by
  dsimp only
  rw [regSolGmix_simplex _ (by simp [Fin.sum_univ_three]; ring)]
  simp [interaction,Fin.sum_univ_three]
  ring

theorem wilsonGmix_identity (x : Amounts n) :
    wilsonGmix (1 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : x i = 0
  · simp [h]
  simp [fraction,wilsonDenom,columnMoment,Matrix.one_apply,ite_mul,h]

theorem wilsonGmix_eq_ideal_add_excess (hx : x ∈ posOrthant n)
    (hd : ∀ i, 0 < wilsonDenom G x i) :
    wilsonGmix G x = gibbsMixing 1 1 x -
      ∑ i, x i * Real.log (wilsonDenom G x i / ∑ j, x j) := by
  simp only [gibbsMixing,one_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let : Nonempty (Fin n) := ⟨i⟩
  have sum := Finset.sum_pos (s := Finset.univ) (fun j _ => hx j) Finset.univ_nonempty
  rw [fraction,moleFraction,Real.log_div (hx i).ne' (hd i).ne',
    Real.log_div (hx i).ne' sum.ne',Real.log_div (hd i).ne' sum.ne']
  ring

theorem wilson_hasFDerivAt (hx : x ∈ posOrthant n) (hd : ∀ i, 0 < wilsonDenom G x i) :
    HasFDerivAt (wilsonGmix G) (potentialDifferential (wilsonChemPot G x)) x := by
  let row (i : Fin n) := potentialDifferential (G i)
  have dr (i : Fin n) : HasFDerivAt (fun z => wilsonDenom G z i) (row i) x := by
    have e : (fun z => wilsonDenom G z i) = ⇑(row i) := by
      ext z; simp [row,wilsonDenom,columnMoment]
    rw [e]; exact (row i).hasFDerivAt
  have hp (i : Fin n) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hp i).mul (((hp i).log (hx i).ne').sub ((dr i).log (hd i).ne'))
  have e : wilsonGmix G =ᶠ[𝓝 x] (fun z =>
      ∑ i, z i * (Real.log (z i)-Real.log (wilsonDenom G z i))) := by
    have hn : ∀ᶠ z in 𝓝 x, ∀ i, wilsonDenom G z i ≠ 0 :=
      eventually_all.mpr fun i => (dr i).continuousAt.eventually_ne (hd i).ne'
    filter_upwards [hn,(orthant_open n).mem_nhds hx] with z hz hz'
    exact Finset.sum_congr rfl fun i _ => congrArg (z i * ·) (Real.log_div (hz' i).ne' (hz i))
  apply HasFDerivAt.congr_of_eventuallyEq _ e
  convert h using 1
  · ext w
    rw [potentialDifferential_apply]
    simp_rw [mul_comm (wilsonChemPot G x _) (w _)]
    rw [wilson_pair]
    simp only [sum_apply,add_apply,
      smul_apply,sub_apply,ContinuousLinearMap.proj_apply,
      smul_eq_mul,Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    have E : row i w = wilsonDenom G w i := by simp [row,wilsonDenom,columnMoment]
    rw [E,fraction,Real.log_div (hx i).ne' (hd i).ne']
    field_simp [(hx i).ne',(hd i).ne']; ring
