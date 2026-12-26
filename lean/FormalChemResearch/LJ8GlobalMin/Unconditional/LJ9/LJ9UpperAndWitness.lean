module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Support.LJ2DSeparationAndWitness

@[expose] public section
set_option warningAsError false

open scoped Matrix.Norms.Frobenius
open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace LJ9GlobalMin
noncomputable section
variable {d N : ℕ}

def U9 : ℝ := -24113360433 / 10^9

/-- Rational trial coordinates with both coordinate reflections preserved exactly. -/
def c2vConfig : Points 3 9 :=
  let p : Config 3 9 :=
    ![![0,0,0],
      ![1109305,5039231,8413859], ![1109305,5039231,-8413859],
      ![1109305,-5039231,8413859], ![1109305,-5039231,-8413859],
      ![8894396,0,4917730], ![8894396,0,-4917730],
      ![5689482,8063334,0], ![5689482,-8063334,0]]
  Matrix.of fun i a => p i a / 10000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem c2v_witness : CollisionFree c2vConfig ∧ ljEnergy 3 9 c2vConfig < U9 := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      norm_num [sqDist, c2vConfig, Fin.sum_univ_three]
  · simp only [ljEnergy, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [U9, ljPair, sqDist, c2vConfig, Fin.sum_univ_three, Fin.lt_def]

theorem sqDist_comm (X : Config d N) (i j : Fin N) : sqDist X i j = sqDist X j i := by
  unfold sqDist
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem two_mul_sum_unordered {F : Fin N → Fin N → ℝ}
    (hsymm : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    2 * (∑ p ∈ unorderedPairs N, F p.1 p.2) = ∑ i, ∑ j, F i j := by
  classical
  rw [unorderedPairs, Finset.sum_filter, ← Fintype.sum_prod_type' F]
  let lower (p : Fin N × Fin N) := if p.1 < p.2 then F p.1 p.2 else 0
  have hpoint (p : Fin N × Fin N) : F p.1 p.2 = lower p + lower p.swap := by
    obtain ⟨i, j⟩ := p
    rcases lt_trichotomy i j with h | rfl | h
    · simp [lower, h, not_lt_of_gt h]
    · simp [lower, hdiag]
    · simp [lower, h, not_lt_of_gt h, hsymm j i]
  change 2 * (∑ p, lower p) = _
  rw [show (∑ p : Fin N × Fin N, F p.1 p.2) = ∑ p, (lower p + lower p.swap) from
    Finset.sum_congr rfl fun p _ => hpoint p]
  rw [Finset.sum_add_distrib, show (∑ p : Fin N × Fin N, lower p.swap) = ∑ p, lower p from
    Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) lower]
  ring

theorem energy_half_sum (V : ℝ → ℝ) (X : Config d N) :
    (∑ p ∈ unorderedPairs N, V (sqDist X p.1 p.2)) = GeneralRigidityUniqueness.pairEnergy V X := by
  have h := two_mul_sum_unordered (F := fun i j => if i = j then 0 else V (sqDist X i j))
    (fun i j => by
      by_cases h : i = j
      · subst j; rfl
      · simp [h, Ne.symm h, sqDist_comm X i j]) (fun i => by simp)
  unfold GeneralRigidityUniqueness.pairEnergy
  rw [← h, ← mul_assoc, show (1/2 : ℝ) * 2 = 1 by norm_num, one_mul]
  exact Finset.sum_congr rfl fun p hp =>  (ite_eq_right (Finset.mem_filter.mp hp).2.ne).symm

theorem lj9_invariant : SymmetryInvariant (ljEnergy 3 9) := by
  intro X Y h
  exact (energy_half_sum ljPair X).trans ((pairEnergy_symmetryInvariant ljPair X Y h).trans
    (energy_half_sum ljPair Y).symm)

theorem lj9_diff (X : Points 3 9) (hf : CollisionFree X) :
    DifferentiableAt ℝ (ljEnergy 3 9) X := by
  apply DifferentiableAt.fun_sum
  intro p hp
  have hd : DifferentiableAt ℝ (fun Z : Points 3 9 => sqDist Z p.1 p.2) X := by
    unfold sqDist
    fun_prop
  have hi := hd.inv (hf _ _ (Finset.mem_filter.mp hp).2.ne).ne'
  exact (hi.pow 6).sub ((hi.pow 3).const_mul 2)

end
end LJ9GlobalMin
