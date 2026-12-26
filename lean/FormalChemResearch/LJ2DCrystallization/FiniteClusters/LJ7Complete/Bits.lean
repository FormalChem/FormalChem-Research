module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Masks

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def bit (m : Nat) : Nat → Bool
  | 0 => (m % 2 == 1)
  | k+1 => bit (m/2) k

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Bits_headBit (a : Bool) (m : Nat) : bit (a.toNat + 2*m) 0 = a := by
  cases a <;> simp [bit]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Bits_tailBit (a : Bool) (m k : Nat) :
    bit (a.toNat + 2*m) (k+1) = bit m k := by
  rw [bit,show (a.toNat + 2*m)/2 = m by cases a <;> simp; omega]

theorem readMask (X : Config 2 7) {m : Nat} (hm : mask X = m) :
    bit m 0 = (edge X 0 1) ∧
    bit m 1 = (edge X 0 2) ∧
    bit m 2 = (edge X 0 3) ∧
    bit m 3 = (edge X 0 4) ∧
    bit m 4 = (edge X 0 5) ∧
    bit m 5 = (edge X 0 6) ∧
    bit m 6 = (edge X 1 2) ∧
    bit m 7 = (edge X 1 3) ∧
    bit m 8 = (edge X 1 4) ∧
    bit m 9 = (edge X 1 5) ∧
    bit m 10 = (edge X 1 6) ∧
    bit m 11 = (edge X 2 3) ∧
    bit m 12 = (edge X 2 4) ∧
    bit m 13 = (edge X 2 5) ∧
    bit m 14 = (edge X 2 6) ∧
    bit m 15 = (edge X 3 4) ∧
    bit m 16 = (edge X 3 5) ∧
    bit m 17 = (edge X 3 6) ∧
    bit m 18 = (edge X 4 5) ∧
    bit m 19 = (edge X 4 6) ∧
    bit m 20 = (edge X 5 6) := by
  rw [← hm]
  unfold mask code
  repeat' apply And.intro
  all_goals repeat' rw [_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Bits_tailBit]
  all_goals exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Bits_headBit _ _

end
end MorseAnd2DLJ.Seven
