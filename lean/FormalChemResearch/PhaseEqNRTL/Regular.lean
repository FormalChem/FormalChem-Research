module

public import FormalChemResearch.PhaseEqNRTL.Coexistence

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

structure RegParams where
  ab : ℝ
  bc : ℝ
  ca : ℝ

abbrev Triple := Amounts 3
def RegParams.table (p : RegParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,p.ab,0; 0,0,p.bc; p.ca,0,0]
abbrev unitWeights : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ => 1
abbrev regSolGmix (p : RegParams) := nrtlGmix p.table unitWeights
abbrev regSolChemPot (p : RegParams) := nrtlChemPot p.table unitWeights
def RegParams.sym (w : ℝ) : RegParams := ⟨w,w,w⟩

def interaction (p : RegParams) (z : Triple) :=
  p.ab * (z 0*z 1) + p.bc * (z 1*z 2) + p.ca * (z 2*z 0)

def regSecondDeriv (p : RegParams) (z w : Triple) :=
  (∑ i, w i ^ 2 / z i) + 2 * interaction p w

variable (p : RegParams) {z w : Triple}

theorem regSolGmix_simplex (hs : ∑ i, z i = 1) :
    regSolGmix p z = (∑ i, z i * Real.log (z i)) + interaction p z := by
  have d (i : Fin 3) : columnMoment unitWeights z i = 1 := by
    simp [columnMoment,unitWeights,hs]
  simp only [regSolGmix,nrtlGmix,gibbsMixing,moleFraction,hs,one_mul,div_one,nrtlExcess,ratio,d]
  simp [nrtlNum,columnMoment,RegParams.table,unitWeights,Fin.sum_univ_three,interaction]
  ring

theorem regSol_euler (hz : z ∈ posOrthant 3) :
    ∑ i, z i * regSolChemPot p z i = regSolGmix p z :=
  nrtl_euler (fun _ _ => one_pos) hz

theorem reg_directional {t : ℝ} (hs : ∑ i, z i = 1) (hw : ∑ i, w i = 0)
    (ht : z+t • w ∈ posOrthant 3) :
    HasDerivAt (deriv (nrtlLine p.table unitWeights z w)) (regSecondDeriv p (z+t • w) w) t := by
  have h := nrtl_line_hasDerivAt_deriv (τ := p.table) (G := unitWeights)
    (fun _ _ => one_pos) hs hw ht
  have dz (i : Fin 3) : columnMoment unitWeights (z+t • w) i = 1 := by
    simp [columnMoment,unitWeights,Finset.sum_add_distrib,← Finset.mul_sum,hs,hw]
  have dw (i : Fin 3) : columnMoment unitWeights w i = 0 := by simp [columnMoment,unitWeights,hw]
  suffices e : nrtlExcessSecondDeriv p.table unitWeights (z+t • w) w = 2 * interaction p w by
    rw [e] at h; exact h
  simp only [nrtlExcessSecondDeriv,residual,dz,dw,div_one,mul_zero,sub_zero]
  simp [nrtlNum,columnMoment,RegParams.table,unitWeights,Fin.sum_univ_three,interaction]
  ring

theorem regConvex_curvature_nonneg (hc : ConvexOn ℝ (OpenSimplex 3) (regSolGmix p))
    (hz : z ∈ OpenSimplex 3) (hw : ∑ i, w i = 0) : 0 ≤ regSecondDeriv p z w := by
  let path (t : ℝ) := z + t • w
  let D := path ⁻¹' posOrthant 3
  have mem (t : ℝ) (ht : t ∈ D) : path t ∈ OpenSimplex 3 := by
    refine ⟨ht,?_⟩
    change ∑ i, path t i = 1
    simp [path,Finset.sum_add_distrib,← Finset.mul_sum,hw,show ∑ i, z i = 1 from hz.2]
  have aff (a b r s : ℝ) (e : a+b=1) :
      path (a • r + b • s) = a • path r + b • path s := by
    ext i
    simp only [path,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -z i * e
  have H : ConvexOn ℝ D (nrtlLine p.table unitWeights z w) := by
    constructor
    · intro r hr s hs a b ha hb e
      change path _ ∈ posOrthant 3
      rw [aff _ _ _ _ e]
      exact convex_posOrthant 3 hr hs ha hb e
    · intro r hr s hs a b ha hb e
      change regSolGmix p (path _) ≤ _
      rw [aff _ _ _ _ e]
      exact hc.2 (mem r hr) (mem s hs) ha hb e
  have hd := H.monotoneOn_deriv fun t ht =>
    (first_path (τ := p.table) (G := unitWeights) (fun _ _ => one_pos) hz.2 hw
      (mem t ht).1).differentiableAt
  have ho : IsOpen D := (orthant_open 3).preimage (show Continuous path by unfold path; fun_prop)
  have h0 : (0:ℝ) ∈ D := by simpa [D,path] using hz.1
  have nonneg := hd.derivWithin_nonneg (x := (0:ℝ))
  rw [derivWithin_of_mem_nhds (ho.mem_nhds h0), (reg_directional p hz.2 hw (mem 0 h0).1).deriv] at nonneg
  simpa [path] using nonneg

def regHessDet (x : Triple) :=
  (1/x 0+1/x 2-2*p.ca)*(1/x 1+1/x 2-2*p.bc) - (1/x 2+p.ab-(p.bc+p.ca))^2
def regSpinodalPoly (z : Triple) :=
  1-2*interaction p z - ((p.ab-p.bc-p.ca)^2 - 4*p.bc*p.ca)*(z 0*z 1*z 2)

theorem regHessDet_spinodal (hz : z ∈ OpenSimplex 3) :
    regHessDet p z * (z 0*z 1*z 2) = regSpinodalPoly p z := by
  have norm : ∑ i, z i = 1 := hz.2
  rw [Fin.sum_univ_three] at norm
  unfold regHessDet regSpinodalPoly interaction
  field_simp [(hz.1 0).ne',(hz.1 1).ne',(hz.1 2).ne']
  linear_combination (norm := ring_nf) z 2 * norm

def island : RegParams := ⟨-4,19/10,19/10⟩
theorem regIsland_spinodal :
    ![1/4,1/4,1/2] ∈ OpenSimplex 3 ∧ regSpinodalPoly island ![1/4,1/4,1/2] = -9/10 := by
  norm_num [OpenSimplex,posOrthant,Fin.forall_fin_succ,Fin.sum_univ_three,regSpinodalPoly,
    island,interaction]

theorem regIsland_not_convex : ¬ ConvexOn ℝ (OpenSimplex 3) (regSolGmix island) := by
  intro hc
  have h := regConvex_curvature_nonneg island hc regIsland_spinodal.1
    (w := ![1,1,-2]) (by norm_num [Fin.sum_univ_three])
  norm_num [regSecondDeriv,interaction,island,Fin.sum_univ_three] at h

theorem regCenter_curvature (r : ℝ) (hw : ∑ i, w i = 0) :
    regSecondDeriv (.sym r) nrtlCenter w = (3-r)*∑ i, w i ^ 2 := by
  rw [Fin.sum_univ_three] at hw
  simp [regSecondDeriv,RegParams.sym,interaction,nrtlCenter,Fin.sum_univ_three]
  linear_combination r * (w 0+w 1+w 2) * hw

theorem regCenter_posDef_iff (r : ℝ) :
    (∀ v : Triple, ∑ i, v i = 0 → v ≠ 0 → 0 < regSecondDeriv (.sym r) nrtlCenter v) ↔ r < 3 := by
  constructor
  · intro h
    have e : ∑ i, ![(1:ℝ),-1,0] i = 0 := by norm_num [Fin.sum_univ_three]
    have ht := h _ e (by intro he; have := congrFun he 0; norm_num at this)
    rw [regCenter_curvature r e] at ht
    norm_num [Fin.sum_univ_three] at ht
    linarith
  · intro hr v hv ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [regCenter_curvature r hv]
    exact mul_pos (sub_pos.mpr hr) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩)
