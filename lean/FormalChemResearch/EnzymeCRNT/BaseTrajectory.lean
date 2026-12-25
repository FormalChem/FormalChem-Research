module

public import FormalChemResearch.EnzymeCRNT.Reduction
public import FormalChemResearch.EnzymeCRNT.BaseCycle

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.BaseCycle
open Matrix

def chart : Coordinates assignment 5 where
  lift := LinearMap.toContinuousLinearMap {
    toFun := embed
    map_add' := by
      intro x y
      funext z
      rcases z with i | i | i <;> fin_cases i <;> norm_num [embed] <;> ring
    map_smul' := by
      intro c x
      funext z
      rcases z with i | i | i <;> fin_cases i <;> norm_num [embed] <;> ring }
  read := LinearMap.toContinuousLinearMap {
    toFun := project
    map_add' := by intro x y; funext i; fin_cases i <;> rfl
    map_smul' := by intro c x; funext i; fin_cases i <;> rfl }
  mem := by
    intro v
    change embed v ∈ _
    rw [← sub_zero (embed v)]
    apply stoich_of_totals
    · norm_num [total,Fin.sum_univ_three,embed]
      ring
    · funext a
      fin_cases a
      norm_num [inventory,enzymeLoad,assignment,Fin.sum_univ_three,embed]
  left := embed_left_inverse
  right := by
    intro z hz
    have hm : z - 0 ∈ (cycleNetwork assignment).stoichSubspace := by simpa
    have h₁ := substrate_total hm
    have h₂ := enzyme_total hm 0
    norm_num [Fin.sum_univ_three,enzymeLoad,assignment] at h₁ h₂
    change embed (project z) = z
    funext w
    rcases w with i | i | i <;> fin_cases i <;> norm_num [embed,project] <;> linarith

theorem derivative_eq (v : Vector) :
    fderiv ℝ (chart.reduced rates reference) 0 v = baseJ *ᵥ v := by
  have hf := ((chart.smooth rates reference).differentiable one_ne_zero 0).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd := hf.comp_hasDerivAt_of_eq 0 hl (by simp)
  apply hd.unique
  change HasDerivAt (fun t : ℝ => project (field (reference + chart.lift (t • v)))) _ 0
  simp_rw [map_smul]
  exact reduced_derivative v

theorem base_nonconvergence : HasNonconvergentTrajectory assignment :=
  chart.witness_implies_trajectory rates_pos reference_steady base_m3_isLyapunovWitness derivative_eq
