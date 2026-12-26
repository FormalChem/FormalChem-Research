module

public import FormalChemResearch.PhaseEqNRTL.Symmetric

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

abbrev nrtlLLLETau := nrtlSymTau 3 (5 * Real.log 2)
abbrev nrtlLLLEG := nrtlGMatrix (nrtlSymTau 3 (1/5)) nrtlLLLETau
abbrev witnessG := nrtlGmix nrtlLLLETau nrtlLLLEG
abbrev witnessMu := nrtlChemPot nrtlLLLETau nrtlLLLEG

theorem nrtl_LLLE_matrix : nrtlLLLEG = nrtlSymG 3 (1/2) := by
  unfold nrtlLLLEG nrtlLLLETau
  rw [nrtl_symmetric_matrix, show (1:ℝ)/5*(5*Real.log 2) = Real.log 2 by ring,
    Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]

def correction (u : ℝ) := 5 * Real.log 2 * u * (1-u) / (1+u)
def localG (u : ℝ) := u * Real.log u + correction u
def separated (z : Amounts 3) := ∑ i, localG (z i)

theorem nrtl_LLLE_simplex_formula {z : Amounts 3} (hs : ∑ i, z i = 1) :
    witnessG z = separated z := by
  have hD (i : Fin 3) : columnMoment nrtlLLLEG z i = (1+z i)/2 := by
    rw [nrtl_LLLE_matrix]
    rw [Fin.sum_univ_three] at hs
    fin_cases i <;> norm_num [columnMoment,nrtlSymG,symmetricTable,Fin.sum_univ_three] <;> linarith
  have hN (i : Fin 3) : nrtlNum nrtlLLLETau nrtlLLLEG z i = 5*Real.log 2*(1-z i)/2 := by
    rw [nrtl_LLLE_matrix]
    rw [Fin.sum_univ_three] at hs
    fin_cases i <;> norm_num [nrtlNum,columnMoment,nrtlLLLETau,nrtlSymTau,nrtlSymG,
      symmetricTable,Fin.sum_univ_three] <;> linarith [congrArg (fun a => Real.log 2 * a) hs]
  simp only [witnessG,nrtlGmix,gibbsMixing,moleFraction,hs,div_one,one_mul,nrtlExcess,
    ratio,hN,hD,separated,localG,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold correction
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

def nrtlCenter : Amounts 3 := fun _ => 1/3
def nrtlInteriorWitness (k : Fin 3) : Amounts 3 := fun i => (1 + if i = k then 1 else 0)/4

theorem center_mem : nrtlCenter ∈ OpenSimplex 3 := by
  constructor
  · intro i; norm_num [nrtlCenter]
  · change ∑ i, nrtlCenter i = 1
    norm_num [nrtlCenter, Fin.sum_univ_three]

theorem rich_mem (k : Fin 3) : nrtlInteriorWitness k ∈ OpenSimplex 3 := by
  constructor
  · intro i; unfold nrtlInteriorWitness; split <;> norm_num
  · change ∑ i, nrtlInteriorWitness k i = 1
    fin_cases k <;> norm_num [nrtlInteriorWitness, Fin.sum_univ_three]

theorem rich_lower (k : Fin 3) : witnessG (nrtlInteriorWitness k) < witnessG nrtlCenter := by
  rw [nrtl_LLLE_simplex_formula (rich_mem k).2, nrtl_LLLE_simplex_formula center_mem.2]
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3^3) (by norm_num : (3:ℝ)^3 < 2^5)
  rw [Real.log_pow,Real.log_pow] at h
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  norm_num at h
  fin_cases k <;> norm_num [separated,localG,correction,Fin.sum_univ_three,nrtlCenter,
    nrtlInteriorWitness,Real.log_div,e] <;> linarith

theorem nrtl_LLLE_not_convex : ¬ ConvexOn ℝ (OpenSimplex 3) witnessG := by
  intro hc
  have avg : ∑ k, (1/3 : ℝ) • nrtlInteriorWitness k = nrtlCenter := by
    ext i; fin_cases i <;> norm_num [Fin.sum_univ_three,nrtlCenter,nrtlInteriorWitness]
  have h := hc.map_sum_le (t := Finset.univ) (w := fun _ : Fin 3 => (1/3:ℝ))
    (fun _ _ => by norm_num) (by norm_num) (fun k _ => rich_mem k)
  rw [avg, Fin.sum_univ_three] at h
  simp only [smul_eq_mul] at h
  linarith [rich_lower 0, rich_lower 1, rich_lower 2]

theorem nrtl_LLLE_negative_tpd (k : Fin 3) :
    tpdFromChemPot witnessMu (nrtlInteriorWitness k) nrtlCenter < 0 := by
  let w := nrtlInteriorWitness k
  let v := w - nrtlCenter
  have hs : ∑ i, w i = 1 := (rich_mem k).2
  have hv : ∑ i, v i = 0 := by
    simp [v, Finset.sum_sub_distrib, hs, show ∑ i, nrtlCenter i = 1 from center_mem.2]
  have hp : nrtlCenter + (0:ℝ) • v ∈ posOrthant 3 := by simpa using center_mem.1
  have hg : ∀ i j, 0 < nrtlLLLEG i j := fun _ _ => Real.exp_pos _
  have h := (nrtl_line_hasDerivAt (τ := nrtlLLLETau) (by decide) hg hp).unique
    (first_path hg center_mem.2 hv hp)
  simp only [zero_smul,add_zero] at h
  have zero : ∑ i, slope nrtlLLLETau nrtlLLLEG v nrtlCenter i = 0 := by
    rw [nrtl_LLLE_matrix]
    unfold v w
    fin_cases k <;> norm_num [slope,residual,ratio,nrtlNum,columnMoment,nrtlSymG,nrtlLLLETau,
      nrtlSymTau,symmetricTable,Fin.sum_univ_three,nrtlInteriorWitness,nrtlCenter] <;> ring
  rw [← tpdFromGrad_eq_tpdFromChemPot (g := witnessG)
    (fun _ hx => (nrtl_euler hg hx).symm) (rich_mem k).1 center_mem.1]
  change witnessG w - witnessG nrtlCenter - ∑ i, witnessMu nrtlCenter i * v i < 0
  rw [h.trans zero,sub_zero]
  exact sub_neg.mpr (rich_lower k)
