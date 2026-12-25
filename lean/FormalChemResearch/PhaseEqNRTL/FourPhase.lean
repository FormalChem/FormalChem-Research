module

public import FormalChemResearch.PhaseEqNRTL.BinaryRegular

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

abbrev criticalParams := RegParams.sym (4 * Real.log 2)
abbrev criticalEnergy := regSolGmix criticalParams
abbrev criticalMu := regSolChemPot criticalParams

def componentG (x : ℝ) := x * Real.log x - (2 * Real.log 2) * x^2

private theorem average_small_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ 2/3) :
    2 * componentG ((a+b)/2) ≤ componentG a + componentG b := by
  let s := a+b
  have hs : 0 < s := add_pos ha hb
  let r := 4*s*Real.log 2
  have hr : r ≤ 2 := by
    unfold r
    have up : s ≤ 2/3 := h
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hs.le]
  have repr (t : ℝ) (ht : t ∈ Ioo 0 1) :
      componentG (s*t) + componentG (s*(1-t)) =
        s * binaryRegular r t + s*Real.log s - 2*Real.log 2*s^2 := by
    rw [componentG,componentG,Real.log_mul hs.ne' ht.1.ne',
      Real.log_mul hs.ne' (sub_pos.mpr ht.2).ne',binaryRegular,(margules_logCoefficients _ _).1]
    unfold r; ring
  have mid : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have mem : a/s ∈ Ioo (0:ℝ) 1 := ⟨div_pos ha hs,(div_lt_one hs).mpr (by unfold s; linarith)⟩
  have ds := dBinary r mid
  rw [show binarySlope r (1/2) = 0 by norm_num [binarySlope]] at ds
  have le := (FormalChem.Foundations.SeparationAndTangent.tangent_line_bounds_and_touches
    (binaryRegular_strict hr).convexOn mid ds.hasDerivWithinAt).1 _ mem
  simp only [zero_mul,add_zero] at le
  have left := repr (1/2) mid
  have right := repr _ mem
  rw [show s*(1-a/s) = b by rw [mul_sub,mul_div_cancel₀ _ hs.ne']; unfold s; ring,
    mul_div_cancel₀ _ hs.ne'] at right
  rw [show 1-(1/2:ℝ) = 1/2 by norm_num,show s*(1/2) = (a+b)/2 by unfold s; ring] at left
  linarith [mul_le_mul_of_nonneg_left le hs.le]

theorem critical_sum {z : Triple} (hz : z ∈ OpenSimplex 3) :
    criticalEnergy z = (∑ i, componentG (z i)) + 2*Real.log 2 := by
  have h : ∑ i, z i = 1 := hz.2
  rw [criticalEnergy,regSolGmix_simplex _ h]
  rw [Fin.sum_univ_three] at h
  simp only [Fin.sum_univ_three,componentG,criticalParams,RegParams.sym,interaction]
  linear_combination (2*Real.log 2*(z 0+z 1+z 2+1))*h

theorem critical_reduction {u : ℝ} (hu : u ∈ Ioo 0 1) :
    criticalBinary u = componentG u + 2*componentG ((1-u)/2) + 2*Real.log 2 := by
  unfold criticalBinary binaryRegular componentG
  rw [(margules_logCoefficients _ _).1,Real.log_div (sub_pos.mpr hu.2).ne' (by norm_num)]
  ring

theorem regFourPhase_global {z : Triple} (hz : z ∈ OpenSimplex 3) :
    criticalEnergy nrtlCenter ≤ criticalEnergy z := by
  have branch (u a b : ℝ) (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) (sum : u+a+b=1)
      (big : 1/3 ≤ u) :
      criticalBinary (1/3) ≤ componentG u + componentG a + componentG b + 2*Real.log 2 := by
    have mem : u ∈ Ioo (0:ℝ) 1 := ⟨hu,by linarith⟩
    have h := critical_min mem
    rw [critical_reduction mem,show 1-u = a+b by linarith] at h
    linarith [average_small_pair ha hb (by linarith)]
  have eq : criticalEnergy nrtlCenter = criticalBinary (1/3) := by
    rw [critical_sum center_mem,critical_reduction (by constructor <;> norm_num)]
    norm_num [nrtlCenter,Fin.sum_univ_three]; ring
  rw [eq,critical_sum hz,Fin.sum_univ_three]
  have norm : ∑ i, z i = 1 := hz.2
  rw [Fin.sum_univ_three] at norm
  by_cases a : 1/3 ≤ z 0
  · exact branch _ _ _ (hz.1 0) (hz.1 1) (hz.1 2) norm a
  by_cases b : 1/3 ≤ z 1
  · linarith [branch _ _ _ (hz.1 1) (hz.1 0) (hz.1 2) (by linarith) b]
  linarith [branch _ _ _ (hz.1 2) (hz.1 0) (hz.1 1) (by linarith) (by linarith)]

def regOrdered (k : Fin 3) : Triple := fun i => 1/6 + if i=k then 1/2 else 0

theorem ordered_mem (k : Fin 3) : regOrdered k ∈ OpenSimplex 3 := by
  fin_cases k <;> norm_num [OpenSimplex,posOrthant,Fin.forall_fin_succ,regOrdered,Fin.sum_univ_three]

theorem regFourPhase_minimum_value :
    criticalEnergy nrtlCenter = -Real.log 3 + 4/3*Real.log 2 ∧
      ∀ k, criticalEnergy (regOrdered k) = criticalEnergy nrtlCenter := by
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  constructor
  · rw [critical_sum center_mem]
    norm_num [nrtlCenter,Fin.sum_univ_three,componentG,Real.log_div]; ring
  · intro k
    rw [critical_sum (ordered_mem k),critical_sum center_mem]
    fin_cases k <;> norm_num [regOrdered,nrtlCenter,Fin.sum_univ_three,componentG,
      Real.log_div,Real.log_inv,h6] <;> ring

theorem regFourPhase_contacts : Function.Injective regOrdered ∧
    ∀ k, nrtlCenter ≠ regOrdered k ∧ criticalMu (regOrdered k) = criticalMu nrtlCenter := by
  constructor
  · intro i j e
    by_contra h
    have := congrFun e i; norm_num [regOrdered,h] at this
  · intro k
    constructor
    · intro e; have := congrFun e k; norm_num [nrtlCenter,regOrdered] at this
    have hc : IsMinOn criticalEnergy (OpenSimplex 3) nrtlCenter := fun _ hw => regFourPhase_global hw
    have hk : IsMinOn criticalEnergy (OpenSimplex 3) (regOrdered k) :=
      fun _ hw => (regFourPhase_minimum_value.2 k).trans_le (regFourPhase_global hw)
    have pos : ∀ i j, 0 < unitWeights i j := fun _ _ => one_pos
    ext i
    exact (potential_at_minimum pos (ordered_mem k) hk i).trans
      ((regFourPhase_minimum_value.2 k).trans (potential_at_minimum pos center_mem hc i).symm)

theorem regFourPhase_support {z : Triple} (hz : z ∈ OpenSimplex 3) :
    0 ≤ tpdFromChemPot criticalMu z nrtlCenter := by
  have hc : IsMinOn criticalEnergy (OpenSimplex 3) nrtlCenter := fun _ hw => regFourPhase_global hw
  have h := potential_at_minimum (G := unitWeights) (fun _ _ => one_pos) center_mem hc
  simp only [tpdFromChemPot,mul_sub,Finset.sum_sub_distrib]
  rw [regSol_euler criticalParams hz.1]
  simp only [criticalMu,regSolChemPot,h,← Finset.sum_mul,show ∑ i, z i = 1 from hz.2,one_mul]
  exact sub_nonneg.mpr (regFourPhase_global hz)

theorem regFourPhase_LLLE :
    IsThreePhaseEquilibrium criticalMu (regOrdered 0) (regOrdered 1) (regOrdered 2) := by
  obtain ⟨inj,e⟩ := regFourPhase_contacts
  have pair (j : Fin 3) (hj : 0 ≠ j) :
      IsCommonTangentEquilibrium criticalMu (regOrdered 0) (regOrdered j) := by
    refine ⟨ordered_mem _,ordered_mem _,inj.ne hj,?_,?_⟩
    · intro i; rw [(e 0).2,(e j).2]
    · intro w hw
      unfold tpdFromChemPot
      rw [(e 0).2]
      exact regFourPhase_support hw
  exact ⟨pair 1 (by decide),pair 2 (by decide),inj.ne (by decide)⟩
