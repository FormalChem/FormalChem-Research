module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Census

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def bit (m : Nat) : Nat → Bool
  | 0 => (m % 2 == 1)
  | k+1 => bit (m/2) k

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Bits_headBit (a : Bool) (m : Nat) : bit (a.toNat + 2*m) 0 = a := by
  cases a <;> simp [bit]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Bits_tailBit (a : Bool) (m k : Nat) :
    bit (a.toNat + 2*m) (k+1) = bit m k := by
  rw [bit,show (a.toNat + 2*m)/2 = m by cases a <;> simp; omega]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Bits_readCode (a b c d e f g h i j k l m n o : Bool) :
    let val := code a b c d e f g h i j k l m n o;
    bit val 0 = a ∧
    bit val 1 = b ∧
    bit val 2 = c ∧
    bit val 3 = d ∧
    bit val 4 = e ∧
    bit val 5 = f ∧
    bit val 6 = g ∧
    bit val 7 = h ∧
    bit val 8 = i ∧
    bit val 9 = j ∧
    bit val 10 = k ∧
    bit val 11 = l ∧
    bit val 12 = m ∧
    bit val 13 = n ∧
    bit val 14 = o := by
  have h : code a b c d e f g h i j k l m n o =
      a.toNat + 2*(b.toNat + 2*(c.toNat + 2*(d.toNat + 2*(e.toNat + 2*(f.toNat + 2*(g.toNat + 2*(h.toNat + 2*(i.toNat + 2*(j.toNat + 2*(k.toNat + 2*(l.toNat + 2*(m.toNat + 2*(n.toNat + 2*(o.toNat + 2*(0))))))))))))))) := by unfold code; ring
  rw [h]
  repeat' apply And.intro
  all_goals repeat' rw [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Bits_tailBit]
  all_goals exact _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Bits_headBit _ _

theorem readMask (X : Config 2 6) {m : Nat} (hm : mask X = m) :
    bit m 0 = edge X 0 1 ∧
    bit m 1 = edge X 0 2 ∧
    bit m 2 = edge X 0 3 ∧
    bit m 3 = edge X 0 4 ∧
    bit m 4 = edge X 0 5 ∧
    bit m 5 = edge X 1 2 ∧
    bit m 6 = edge X 1 3 ∧
    bit m 7 = edge X 1 4 ∧
    bit m 8 = edge X 1 5 ∧
    bit m 9 = edge X 2 3 ∧
    bit m 10 = edge X 2 4 ∧
    bit m 11 = edge X 2 5 ∧
    bit m 12 = edge X 3 4 ∧
    bit m 13 = edge X 3 5 ∧
    bit m 14 = edge X 4 5 := by
  rw [← hm]
  exact _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Bits_readCode (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 3 4) (edge X 3 5) (edge X 4 5)

end
end MorseAnd2DLJ.Six
