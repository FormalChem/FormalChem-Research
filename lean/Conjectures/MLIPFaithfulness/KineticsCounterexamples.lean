import Conjectures.MLIPFaithfulness.OERFaithfulness

namespace Conjectures.MLIPFaithfulness.OER
open Papers.ElectrocatalysisScalingWall
noncomputable section

def U₀ : ℝ := 123/100
def A : Energy := ![86/100,246/100,406/100]
def B : Energy := ![86/100,249/100,406/100]

abbrev Errors := Energy × Energy
def mae (d : Errors) : ℝ := ((∑ i, |d.1 i|) + ∑ i, |d.2 i|)/6
def common : Errors := (fun _ => -2/100, fun _ => -2/100)
def mixed : Errors := (common.1, ![2/100,-2/100,-2/100])
def smaller : Errors := (![-1/100,1/100,-1/100], ![1/100,-1/100,1/100])

private theorem value (G : Energy) (v : ℝ) (i : Fin 4)
    (hi : steps U₀ G i - U₀ = v) (h : ∀ j, steps U₀ G j ≤ steps U₀ G i) :
    eta U₀ G = v := by
  rw [← hi]
  exact congrArg (fun z => z - U₀)
    (le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ => h j)
      (Finset.le_sup' _ (Finset.mem_univ i)))

theorem nominal :
    A 2 - A 0 = 32/10 ∧ B 2 - B 0 = 32/10 ∧ B 1 - A 1 = 3/100 ∧
    eta U₀ A = 37/100 ∧ eta U₀ B = 40/100 ∧ eta U₀ A < eta U₀ B := by
  have ha : eta U₀ A = 37/100 := by
    apply value _ _ 1 <;> norm_num [steps, oerSteps, U₀, A]
    intro j; fin_cases j <;> norm_num
  have hb : eta U₀ B = 40/100 := by
    apply value _ _ 1 <;> norm_num [steps, oerSteps, U₀, B]
    intro j; fin_cases j <;> norm_num
  rw [ha,hb]
  norm_num [A,B]

def preserves (d : Errors) := eta U₀ (A + d.1) < eta U₀ (B + d.2)
def reverses (d : Errors) := eta U₀ (B + d.2) < eta U₀ (A + d.1)

theorem common_preserves : mae common = 2/100 ∧ preserves common := by
  have ha : eta U₀ (A + common.1) = 37/100 := by
    apply value _ _ 1 <;> norm_num [steps, oerSteps, U₀, A, common]
    intro j; fin_cases j <;> norm_num
  have hb : eta U₀ (B + common.2) = 40/100 := by
    apply value _ _ 1 <;> norm_num [steps, oerSteps, U₀, B, common]
    intro j; fin_cases j <;> norm_num
  unfold preserves
  rw [ha,hb]
  norm_num [mae,common,Fin.sum_univ_succ]

theorem equal_mae_reversal : eta U₀ A < eta U₀ B ∧ mae common = 2/100 ∧
    mae mixed = mae common ∧ preserves common ∧ reverses mixed := by
  have ha : eta U₀ (A + mixed.1) = 37/100 := by
    apply value _ _ 1 <;> norm_num [steps, oerSteps, U₀, A, mixed, common]
    intro j; fin_cases j <;> norm_num
  have hb : eta U₀ (B + mixed.2) = 36/100 := by
    apply value _ _ 1 <;> norm_num [steps, oerSteps, U₀, B, mixed, common]
    intro j; fin_cases j <;> norm_num
  refine ⟨nominal.2.2.2.2.2, common_preserves.1, ?_, common_preserves.2, ?_⟩
  · norm_num [mae,common,mixed,Fin.sum_univ_succ]
  · unfold reverses; rw [ha,hb]; norm_num

theorem lower_mae_reversal : eta U₀ A < eta U₀ B ∧ mae common = 2/100 ∧
    mae smaller = 1/100 ∧ mae smaller < mae common ∧ preserves common ∧ reverses smaller := by
  have ha : eta U₀ (A + smaller.1) = 39/100 := by
    apply value _ _ 1 <;> norm_num [steps, oerSteps, U₀, A, smaller]
    intro j; fin_cases j <;> norm_num
  have hb : eta U₀ (B + smaller.2) = 38/100 := by
    apply value _ _ 1 <;> norm_num [steps, oerSteps, U₀, B, smaller]
    intro j; fin_cases j <;> norm_num
  refine ⟨nominal.2.2.2.2.2, common_preserves.1, ?_, ?_, common_preserves.2, ?_⟩
  · norm_num [mae,smaller,Fin.sum_univ_succ]
  · norm_num [mae,smaller,common,Fin.sum_univ_succ]
  · unfold reverses; rw [ha,hb]; norm_num

end
end Conjectures.MLIPFaithfulness.OER
